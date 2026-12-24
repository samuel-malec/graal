package demo;

/**
 * A load forwarded across a call. {@code length} reads only {@code Link.next} and writes nothing, so its kill set is
 * empty: after the call, {@code counter.value} still holds the 5 stored before it.
 *
 * <pre>
 *   graal      the call kills any(): demo loads Counter.value again after it
 *   graal-ipo  the call kills only the VM's state: the load is gone, demo returns 5 + n
 * </pre>
 */
public class Forward {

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

    static int demo(Counter counter, Link list) {
        counter.value = 5;
        int n = length(list);
        return counter.value + n;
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
        System.out.println(demo(shared, list(args.length + 3)));
    }
}
