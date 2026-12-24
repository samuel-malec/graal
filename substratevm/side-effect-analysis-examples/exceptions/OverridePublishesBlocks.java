package exceptions;

/**
 * An exception class whose fillInStackTrace() publishes the exception before locking it costs every
 * constructor of Throwable its second kill set: Throwable's constructors call fillInStackTrace(),
 * and with this class in the image the lock may be an acquire. So creating any exception keeps its
 * normal kill set (any), and the load stays, with the exception model too.
 */
public class OverridePublishesBlocks {

    static class Counter { int value; }

    static class Published extends RuntimeException {
        static Published last;

        Published(String message) {
            super(message);
        }

        @Override
        public Throwable fillInStackTrace() {
            last = this;
            synchronized (this) {
                return super.fillInStackTrace();
            }
        }
    }

    static int demo(Counter counter) {
        counter.value = 5;
        IllegalStateException e = new IllegalStateException("not ready");
        return counter.value + (e != null ? 0 : 1);
    }

    public static void main(String[] args) {
        Published published = new Published("published");
        System.out.println(demo(new Counter()) + " " + (Published.last == published));
    }
}
