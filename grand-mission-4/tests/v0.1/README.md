# Superseded: experiments of version 0.1
Everything here was measured on a **shortened** function: `Tower(kappa, Kmax=100)` left out all polygon blocks with more than 100 corners
(19, 21, 25 and 29 blocks for kappa = 10,000, 30,000, 100,000 and 300,000, about 19 to 22% of the starting gap). Version 0.1 of the paper wrongly called these numbers
measurements on the tower function. The settings were printed rounded and their full values were not saved, so the heavy-ball numbers cannot be repeated exactly.
Kept as a record only; the independent audit of version 0.1 found the error. The stress logs remain valid tests of the lower bound (dropping nonnegative terms and over-counting the
start gap can only make that test harder), but they too are replaced by runs with all blocks in `../results/`.
