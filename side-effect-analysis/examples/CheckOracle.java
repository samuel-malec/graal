/**
 * The check oracle's test (branch c-oracle; -H:CheckOracleSites, CheckOraclePhase). {@code read} has a cast, null checks and a
 * bounds check. Where the loop calls it, all of them pass, as the program uses it: the objects at even indices are Boxes and the
 * index is below the array's length, which the compiler can't see (the arrays are in static fields, and the array of objects also
 * holds an Other). Where the second call calls it, the cast fails, and the program catches the exception.
 * <p>
 * Folding the loop's checks must leave the output as it is (606000 1). Folding the second call's cast must change it: the image
 * then reads an Other as a Box and catches nothing, which shows the check is gone.
 */
public class CheckOracle {
    static final class Box {
        final int value;

        Box(int value) {
            this.value = value;
        }
    }

    static final class Other {
        final int value;

        Other(int value) {
            this.value = value;
        }
    }

    static Object[] mixed;
    static int[] small;

    static int read(Object o, int[] a, int i) {
        Box b = (Box) o;
        return b.value + a[i];
    }

    public static void main(String[] args) {
        mixed = new Object[]{new Box(1), new Other(20), new Box(3)};
        small = new int[]{100, 200, 300};
        long total = 0;
        for (int n = 0; n < 3_000; n++) {
            total += read(mixed[(n % 2) * 2], small, n % 3);
        }
        int caught = 0;
        try {
            total += read(mixed[1], small, 0);
        } catch (ClassCastException e) {
            caught++;
        }
        System.out.println(total + " " + caught);
    }
}
