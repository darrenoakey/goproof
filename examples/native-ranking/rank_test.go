package rank

import "testing"

func TestOrder(t *testing.T) {
	for _, tc := range []struct{ a, b, high, low int32 }{
		{2, 6, 6, 2}, {6, 2, 6, 2}, {4, 4, 4, 4}, {-1 << 31, 1<<31 - 1, 1<<31 - 1, -1 << 31},
	} {
		if high, low := Order(tc.a, tc.b); high != tc.high || low != tc.low {
			t.Fatalf("Order(%d, %d) = %d, %d", tc.a, tc.b, high, low)
		}
	}
}
