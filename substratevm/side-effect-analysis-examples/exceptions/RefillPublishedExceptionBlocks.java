package exceptions;

/**
 * Filling in the stack trace of a new exception that is already in a static field keeps the load.
 * Another thread may have read the field, locked the exception, written the value and unlocked
 * it; once fillInStackTrace has taken the lock, this thread must see that write. The call's
 * receiver was stored before the call, so the call keeps its normal kill set (any).
 */
public class RefillPublishedExceptionBlocks {

    static class Counter { int value; }

    static IllegalStateException last;

    static int demo(Counter counter) {
        IllegalStateException e = new IllegalStateException("published");
        last = e;
        counter.value = 5;
        e.fillInStackTrace();
        return counter.value;
    }

    public static void main(String[] args) {
        System.out.println(demo(new Counter()) + " " + (last != null));
    }
}
