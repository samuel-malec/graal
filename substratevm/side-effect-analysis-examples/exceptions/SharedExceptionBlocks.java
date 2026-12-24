package exceptions;

/**
 * Filling in the stack trace of an exception other threads can see keeps the load. The exception is
 * in a static field: another thread may lock it, write the value and unlock it; once
 * fillInStackTrace has taken the lock, this thread must see that write. The call is on no new
 * object, so it keeps its normal kill set (any), with the exception model too.
 */
public class SharedExceptionBlocks {

    static class Counter { int value; }

    static final IllegalStateException SHARED = new IllegalStateException("shared");
    static Counter shared = new Counter();

    static int demo() {
        Counter counter = shared;
        counter.value = 5;
        SHARED.fillInStackTrace();
        return counter.value;
    }

    public static void main(String[] args) {
        System.out.println(demo());
    }
}
