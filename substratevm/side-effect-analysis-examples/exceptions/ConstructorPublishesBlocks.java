package exceptions;

/**
 * A constructor that stores its object in a static field and then locks it keeps the load. After
 * the store another thread may see the object, so the lock may be an acquire: the constructor has
 * no second kill set, and a call to it kills anything, with the exception model too. (Storing the
 * object without locking it afterwards would cost nothing: the constructors it calls first, super,
 * run before the store, on an object no other thread can see.)
 */
public class ConstructorPublishesBlocks {

    static class Counter { int value; }

    static class Registered extends RuntimeException {
        static Registered last;
        static int registered;

        Registered(String message) {
            super(message);
            last = this;
            synchronized (this) {
                registered++;
            }
        }
    }

    static int demo(Counter counter) {
        counter.value = 5;
        new Registered("registered");
        return counter.value;
    }

    public static void main(String[] args) {
        System.out.println(demo(new Counter()) + " " + Registered.registered);
    }
}
