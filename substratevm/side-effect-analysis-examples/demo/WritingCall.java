package demo;

/**
 * The control for {@link Forward}: {@code countInto} writes {@code Counter.value}, so its kill set names that field
 * and the load after the call has to stay in both images.
 *
 * <pre>
 *   graal      the call kills any(): the load stays
 *   graal-ipo  the call kills Counter.value (and the VM's state): the load stays too
 * </pre>
 *
 * It is also the program of the false-claim control. Claiming that countInto writes nothing
 * ({@code -H:SideEffectAnalysisClaimWritesNothing}) lets Graal return a stale value, and the image prints a smaller number
 * than the JVM. The list is long so that the inliner can't unroll all of the recursion: a call to countInto has to stay.
 */
public class WritingCall {

    static final class Counter {
        int value;
    }

    static final class Link {
        final Link next;

        Link(Link next) {
            this.next = next;
        }
    }

    /** Recursive, so that the inliner can't remove the call; writes Counter.value once per link. */
    static void countInto(Counter counter, Link link) {
        if (link != null) {
            counter.value++;
            countInto(counter, link.next);
        }
    }

    static int demo(Counter counter, Link list) {
        counter.value = 5;
        countInto(counter, list);
        return counter.value;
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
        System.out.println(demo(shared, list(args.length + 100)));
    }
}
