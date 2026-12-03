package demo;

/**
 * A load that leaves a loop, the mechanism of AWFY's Queens. Nothing in the loop writes {@code Counter.value}, but the
 * loop calls {@code length}, which stays a call.
 *
 * <pre>
 *   graal      the call kills any(): Counter.value is loaded in every iteration, a "(loop)" load in counts.txt
 *   graal-ipo  the call kills only the VM's state: the load is scheduled once, before the loop
 * </pre>
 */
public class Loop {

    static final class Counter {
        int value;
    }

    static final class Link {
        final Link next;

        Link(Link next) {
            this.next = next;
        }
    }

    /** Recursive, so that the inliner can't remove the call. */
    static int length(Link link) {
        return link == null ? 0 : 1 + length(link.next);
    }

    static int demo(Counter counter, Link list, int times) {
        int sum = 0;
        for (int i = 0; i < times; i++) {
            sum += length(list) + counter.value;
        }
        return sum;
    }

    /** Published, so that escape analysis can't take the counter apart when demo is inlined into main. */
    static Counter shared;

    static Link list(int n) {
        Link list = null;
        for (int i = 0; i < n; i++) {
            list = new Link(list);
        }
        return list;
    }

    public static void main(String[] args) {
        shared = new Counter();
        shared.value = 7;
        // Not a constant, so that Graal can't unroll the loop.
        System.out.println(demo(shared, list(3), args.length + 1000));
    }
}
