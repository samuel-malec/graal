package exceptions;

/**
 * Creating an exception with a cause calls the cause's toString(), which may do anything, on an
 * object other threads may see. The second kill set of Throwable(Throwable) is then any, and the
 * load after `new RuntimeException(cause)` stays, with the exception model too.
 */
public class WithCauseBlocks {

    static class Counter { int value; }

    static RuntimeException last;

    static int demo(Counter counter, Throwable cause) {
        counter.value = 5;
        last = new RuntimeException(cause);
        return counter.value;
    }

    public static void main(String[] args) {
        System.out.println(demo(new Counter(), new IllegalStateException("cause")) + " " + last.getMessage());
    }
}
