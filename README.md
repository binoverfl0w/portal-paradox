# The portal paradox, proved in Lean

A cube sits still. A portal slams down over it. The other portal doesn't move.
Does the cube **plop** out (A), or **fly** out (B)?

It flies out, at the speed the portal came down.

[![Watch the 56 second film](poster.jpg)](portal-paradox.mp4)

**[Watch the film](portal-paradox.mp4)** (56 seconds, with sound)

## What is assumed

| | Assumption | If you drop it |
|---|---|---|
| 1 | Only the entrance moves, at a steady speed `v`. The cube and the exit are still. | If the exit moves too, you have a hoop |
| 2 | A portal is a doorway: what reaches the entrance is at the exit in the same moment | Part of the cube is nowhere |
| 3 | The cube keeps its shape | The door crushes the cube |
| 4 | Nothing touches the cube once it is out, so it keeps its speed | Something invisible stops it in mid-air |

Nowhere does it assume that the cube leaves at speed `v`. That is what gets proved.

## Why it flies

Cut the cube into slices. After a time `t`, the portal has come down by `v * t`, so the
slice at that depth is just arriving at the exit. The front of the cube is still `v * t`
ahead of that slice, because the cube keeps its shape. So the front is `v * t` out of the
portal: the cube is already moving at `v` while it comes through. Once it is out, nothing
stops it.

## What is proved

| Theorem | In words |
|---|---|
| `B` | With a still exit, every slice moves at exactly `v` once the cube is out |
| `never_rests` | With a still exit, every slice that is through keeps getting further away |
| `not_A` | So the cube does not plop |
| `hoop` | If the exit backs away as fast as the entrance comes down, the cube stays put |
| `world` | The assumptions do not contradict each other |

`hoop` is why A feels right. Drop a hula hoop over a cube and the cube doesn't launch. But
both sides of a hoop move together, and in the paradox the exit stands still. In general
the cube leaves at `v + e`, where `e` is the speed of the exit: `e = 0` in the paradox,
`e = -v` for a hoop.

[PortalParadoxCheck.lean](PortalParadoxCheck.lean) shows that the assumptions are needed.
It drops a still exit, the doorway, the shape and the "nothing touches it" rule one at a
time, and each time it builds a world where the cube plops. To defend A, you have to give
up one of them.

## What is not proved

Lean shows what follows from the assumptions, not that a real portal would obey them.
Gravity and air are left out, and a real cube hit by a fast portal might bend or break.

## Check it yourself

Paste [PortalParadox.lean](PortalParadox.lean) into
[live.lean-lang.org](https://live.lean-lang.org), or install
[Lean](https://lean-lang.org/install/) and run:

```sh
lean PortalParadox.lean
lean PortalParadoxCheck.lean
```

No errors means every step was accepted. Each file ends by printing the axioms its theorems
use, which are Lean's three standard ones. Written for Lean 4.37.1. Mathlib is not needed.

The film was made with [Bloodshot](https://github.com/anomalyco/bloodshot).
