# Cost of lowering the order-29 threshold

These are diagnostic runs of the upstream C++ enumerator. They are
separate from the one-point extension proof in `Upper29`. The cutoff
argument is strict. For a row labeled q we supplied q·7¹²−1.

| q | C++ calls on the last level | profile pairs attempted | terminal rows |
|---:|---:|---:|---:|
|343|47,634|3,074|29|
|336|929,560|417,008|287|
|329|33,047,379|66,017,760|7,713|

The columns are literal counters from `order29.cpp`. They are neither
proof-node counts nor forecasts for the Lean checker. At 329 the
profile-pair counter is over twenty thousand times its value at 343.
The existing paper's strict search at 320·7¹² reports 1,062,989 rows.
Counting only final rows would understate the work of proving that
every admissible extension reaches one of those rows.

## Reproduce

From the project root, on a Linux computer with a C++20 compiler,
OpenMP and GMP, use a fresh output directory.

```sh
mkdir -p pilot-output
g++ -std=c++20 -O3 -fopenmp order29.cpp -lgmp -o pilot-output/order29
for q in 343 336 329
do
  pilot-output/order29 "$((q * 13841287201 - 1))" 2 "pilot-output/$q.txt" >"pilot-output/$q.log"
done
python -B research/pilot/align.py pilot-output/343.txt
```

The terminal table at 343 is also included. The shorter verification
`python -B research/pilot/align.py` uses that table. See
`../logs/pilot-alignment.log` for the explicit permutations.

## Why 29 here and 37 in Lean?

The C++ code tests local quadratic symbols. Our certified enumeration
does not need this filter. For the comparison only, `align.py`
recomputes the leading minors of each Lean terminal by integer Bareiss
elimination and evaluates the product of Hilbert symbols at the same
15 primes. The eight nodes numbered 0, 2, 3, 4, 5, 10, 11, 13 give
−1 at the prime 2. The finite test leaves 29 nodes. The script finds
a simultaneous row-and-column permutation for each of those 29
towards the C++ output, and conversely for each C++ row, and checks
all 841 entries after each permutation.

This comparison is external. The Lean proof instead routes all 37
terminal nodes through its own exclusions. It needs neither the
comparison file nor a local-global theorem for quadratic forms.
