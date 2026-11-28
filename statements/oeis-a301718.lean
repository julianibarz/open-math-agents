import Mathlib

/-!
# A301718: Coordination sequence for node of type V2 in kre 2-D tiling

Source: https://oeis.org/A301718
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ 28*n/5. (Stefano Spezia, Mar 29 2023)

Conventions:
- OEIS offset is 0 (data: 1, 5, 11, 17, 23, 28, 33, 39, 45, 51, 56, 61, ... for n = 0, 1, 2, ...).
- The kre 2-D tiling (RCSR layer kre, Galebach 2-uniform tiling #18, plane group p6mm)
  is the planar edge-to-edge tiling by unit equilateral triangles and unit squares with
  two vertex orbits: V1 of type 3^6 (degree 6) and V2 of type 3^2.4.3.4 (degree 5).
- Using the 60-degree hexagonal translation lattice with basis vectors of length 1 + sqrt(3),
  each unit cell (x, y) in Z x Z contains one V1 vertex center x y at the lattice point and
  six V2 vertices ring x y k (k in Fin 6) forming the unit regular hexagon around it at
  angles 30 + 60*k degrees. Unit-length edges join center x y to ring x y k for all k,
  join ring x y k to ring x y (k + 1) and ring x y (k + 5) around the hexagon, and cross
  the adjacent squares to join ring x y k to ring (x + d1.1) (y + d1.2) (k + 2) where
  d1 = dir k and to ring (x + d2.1) (y + d2.2) (k + 4) where d2 = dir (k + 1).
- All six V2 vertices per unit cell lie in a single symmetry orbit under p6mm; we fix
  ring 0 0 0 as the root vertex of type V2.
- bfsLayer n computes the pair (ball n, sphere n) of vertices at graph distance at most n
  and at exact graph distance n from ring 0 0 0, via breadth-first expansion along the
  symmetric irreflexive adjacency relation neighbors.
- a n = (bfsLayer n).2.card is the coordination sequence at distance n from ring 0 0 0.
- The symbol ~ is read as asymptotic equivalence of a(n) and 28*n/5 as n tends to infinity
  over the reals (Asymptotics.IsEquivalent Filter.atTop).
-/

namespace OMA.S_oeis_a301718

/-- Vertices of the kre 2-uniform tiling: in each hexagonal lattice cell (x, y),
center x y is the unique V1 vertex (type 3^6) and ring x y k (k in Fin 6) are the
six V2 vertices (type 3^2.4.3.4) forming the unit regular hexagon around it. -/
inductive Vertex where
  | center (x y : ℤ)
  | ring (x y : ℤ) (k : Fin 6)
  deriving DecidableEq

/-- The six unit steps of the 60-degree hexagonal translation lattice. -/
def dir : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (-1, 0)
  | ⟨4, _⟩ => (0, -1)
  | ⟨5, _⟩ => (1, -1)

/-- Adjacent vertices in the kre tiling graph (degree 6 at V1, degree 5 at V2). -/
def neighbors : Vertex → Finset Vertex
  | Vertex.center x y =>
      {Vertex.ring x y 0, Vertex.ring x y 1, Vertex.ring x y 2,
       Vertex.ring x y 3, Vertex.ring x y 4, Vertex.ring x y 5}
  | Vertex.ring x y k =>
      let d1 := dir k
      let d2 := dir (k + 1)
      {Vertex.center x y,
       Vertex.ring x y (k + 1),
       Vertex.ring x y (k + 5),
       Vertex.ring (x + d1.1) (y + d1.2) (k + 2),
       Vertex.ring (x + d2.1) (y + d2.2) (k + 4)}

/-- One breadth-first search step: given (visited, frontier), computes the next
closed ball and next sphere of vertices at exact distance d + 1. -/
def bfsStep (p : Finset Vertex × Finset Vertex) : Finset Vertex × Finset Vertex :=
  let next := p.2.biUnion neighbors \ p.1
  (p.1 ∪ next, next)

/-- The pair (ball n, sphere n) of vertices at graph distance at most n and exact
graph distance n from the root V2 vertex ring 0 0 0. -/
def bfsLayer : ℕ → Finset Vertex × Finset Vertex
  | 0 => ({Vertex.ring 0 0 0}, {Vertex.ring 0 0 0})
  | n + 1 => bfsStep (bfsLayer n)

/-- The coordination sequence a(n) for node of type V2 in the kre 2-D tiling:
the number of vertices at exact graph distance n from ring 0 0 0. -/
def a (n : ℕ) : ℕ := (bfsLayer n).2.card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 28 * (n : ℝ) / 5) := by
  sorry

end OMA.S_oeis_a301718
