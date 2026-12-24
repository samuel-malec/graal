package exceptions;

/**
 * With the exception model, the load after creating an exception reads the value stored before it.
 * Creating an exception locks it and walks the stack. While no other thread can see the exception,
 * its lock orders nothing, and the walk writes only its own objects and the exception. Without the
 * model the constructor call kills anything, and the load stays.
 */
public class LoadAcrossNewException {

    static class Counter { int value; }

    static IllegalStateException last;

    static int demo(Counter counter, int n) {
        int sum = 0;
        for (int i = 0; i < n; i++) {
            counter.value = i;
            IllegalStateException e = new IllegalStateException("not ready");
            sum += counter.value;
            last = e;
        }
        return sum;
    }

    public static void main(String[] args) {
        System.out.println(demo(new Counter(), args.length + 3) + " " + (last != null));
    }
}
