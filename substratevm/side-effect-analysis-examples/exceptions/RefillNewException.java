package exceptions;

/**
 * With the exception model, filling in the stack trace of an exception just created, before
 * anything else has seen it, keeps the value stored before it. The call's receiver is a new object
 * that nothing has seen yet (its constructor keeps it unpublished), so the call uses its second
 * kill set: the lock of the exception orders nothing.
 */
public class RefillNewException {

    static class Counter { int value; }

    static IllegalStateException last;

    static int demo(Counter counter) {
        IllegalStateException e = new IllegalStateException("refilled");
        counter.value = 5;
        e.fillInStackTrace();
        int value = counter.value;
        last = e;
        return value;
    }

    public static void main(String[] args) {
        System.out.println(demo(new Counter()) + " " + (last != null));
    }
}
