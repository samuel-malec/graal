package demo;

/**
 * The limit: {@link Forward} again, except that {@code length} may throw. Making an exception runs
 * {@code Throwable}'s constructor, which fills in the stack trace under a lock. A lock may order this thread with
 * another, so the kill set of {@code length} is any, and so is every caller's. This is the commonest first blocker in
 * real programs (F100): on PetClinic, 6,962 program methods are any because of it.
 *
 * <pre>
 *   graal      the call kills any(): the load stays
 *   graal-ipo  the call still kills any(): the load stays, although length writes no field of the program
 * </pre>
 */
public class Opaque {

    static final class Counter {
        int value;
    }

    static final class Link {
        final Link next;

        Link(Link next) {
            this.next = next;
        }
    }

    /** Recursive, so that the inliner can't remove the call; the throw never happens, but the analysis can't know. */
    static int length(Link link) {
        if (link == null) {
            return 0;
        }
        if (link.next == link) {
            throw new IllegalStateException("a cycle");
        }
        return 1 + length(link.next);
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
