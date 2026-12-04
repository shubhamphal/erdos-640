module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open SimpleGraph

namespace Erdos640

def HasHighChromaticOddCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length ∧
    (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

def IsPathUnion {V : Type*} (G : SimpleGraph V) (t : ℕ) (X : Set V) : Prop :=
  ∃ m : ℕ, m ≤ t ∧ ∃ (a b : Fin m → V) (p : ∀ i : Fin m, G.Walk (a i) (b i)),
    (∀ i : Fin m, (p i).IsPath) ∧ X = {x : V | ∃ i : Fin m, x ∈ (p i).support}

def HasBoundedMultiPathChromatic {V : Type*} (G : SimpleGraph V) (t r : ℕ) : Prop :=
  ∀ X : Set V, IsPathUnion G t X → (G.induce X).Colorable r

def HasBoundedPathChromatic {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → (G.induce {x | x ∈ p.support}).Colorable r

def HasOddGirthGt {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → g < p.length

def IsInducedPathFree {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ¬ ∃ f : Fin l → V, Function.Injective f ∧
    ∀ i j : Fin l, G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

def categoryDim : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | M + 3 => (M + 2) * categoryDim (M + 2) + (M + 2) * (M + 1) / 2


theorem cubical_tucker_fan (n K : ℕ) (hK : 1 ≤ K)
    (lam : (Fin (n + 1) → ℤ) → ℤ)
    (hrange : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (K : ℤ)) →
      lam v ≠ 0 ∧ |lam v| ≤ (n + 1 : ℤ))
    (hantip : ∀ v : Fin (n + 1) → ℤ, (∀ i, |v i| ≤ (K : ℤ)) →
      (∃ i, |v i| = (K : ℤ)) → lam (-v) = -lam v) :
    ∃ u v : Fin (n + 1) → ℤ,
      (∀ i, |u i| ≤ (K : ℤ)) ∧ (∀ i, |v i| ≤ (K : ℤ)) ∧
      (∀ i, |u i - v i| ≤ 1 ∧ 0 ≤ u i * v i) ∧ lam u = -lam v := by
  sorry

theorem linf_sphere_symm_category (D : ℕ) (hD : 1 ≤ D)
    (O : Fin D → Set (Fin (D + 1) → ℝ))
    (hopen : ∀ j : Fin D, IsOpen (O j))
    (hdisj : ∀ j : Fin D, Disjoint (O j) (-O j)) :
    ¬ ({x : Fin (D + 1) → ℝ | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1} ⊆
        ⋃ j : Fin D, (O j ∪ -O j)) := by
  sorry

theorem categoryDim_closed_form (M : ℕ) (hM : 3 ≤ M) :
    2 * categoryDim M = ∑ j ∈ Finset.range (M - 2), (M - 1).factorial / j.factorial := by
  sorry

theorem erdos_640_at_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : (3 : ℕ∞) ≤ G.chromaticNumber) : HasHighChromaticOddCycle G 3 := by
  sorry

theorem erdos_640_three_threshold_sharp :
    (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 ∧
      ¬ HasHighChromaticOddCycle (⊤ : SimpleGraph (Fin 2)) 3 := by
  sorry

theorem exists_connected_high_chromatic_oddGirth_multiPath_three_colorable
    (N t g : ℕ) (hN : 3 ≤ N) (ht : 1 ≤ t) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧
      G.chromaticNumber = (N : ℕ∞) ∧
      HasOddGirthGt G g ∧
      G.CliqueFree 3 ∧
      HasBoundedMultiPathChromatic G t 3 ∧
      HasBoundedPathChromatic G 3 ∧
      (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
        (G.induce {x | x ∈ p.support}).chromaticNumber ≤ 3) ∧
      HasHighChromaticOddCycle G 3 := by
  sorry

theorem not_gyarfas_path_colour_conjecture (g : ℕ) (hg : 3 ≤ g) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      G.Connected → HasOddGirthGt G g → HasBoundedPathChromatic G 3 →
        G.chromaticNumber ≤ (N : ℕ∞) := by
  sorry

theorem cameron_clow_unbounded_ratio (c : ℝ) (g : ℕ) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ HasOddGirthGt G g ∧ HasBoundedPathChromatic G 3 ∧
        3 * c < (G.chromaticNumber.toNat : ℝ) := by
  sorry

theorem erdos_640_false_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k := by
  sorry

theorem not_erdos_640 :
    ¬ (∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k) := by
  sorry

theorem erdos_640_iff_eq_three (k : ℕ) (hk : 3 ≤ k) :
    (∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → HasHighChromaticOddCycle G k) ↔ k = 3 := by
  sorry

theorem highChromaticOddCycle_of_hereditary_path_threshold {n : ℕ} (G : SimpleGraph (Fin n))
    (k m : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m)
    (hpath : ∀ S : Set (Fin n), (m : ℕ∞) ≤ (G.induce S).chromaticNumber →
      ∃ (a b : S) (p : (G.induce S).Walk a b), p.IsPath ∧
        (k : ℕ∞) ≤ ((G.induce S).induce {x | x ∈ p.support}).chromaticNumber)
    (hG : ((2 * m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    HasHighChromaticOddCycle G k := by
  sorry

theorem chromaticNumber_le_mul_log_of_boundedPathChromatic {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (r : ℕ) (hr : HasBoundedPathChromatic G r) :
    G.chromaticNumber ≤ ((r * (Nat.log 2 n + 1) : ℕ) : ℕ∞) := by
  sorry

theorem chromaticNumber_le_of_not_hasHighChromaticOddCycle {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (k : ℕ) (hk : 3 ≤ k) (hno : ¬ HasHighChromaticOddCycle G k) :
    G.chromaticNumber ≤ ((2 * (k - 1) * (Nat.log 2 n + 1) + 2 : ℕ) : ℕ∞) := by
  sorry

theorem chromaticNumber_le_of_indep_and_multiPathChromatic {n : ℕ} (G : SimpleGraph (Fin n))
    (a t r : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hind : Gᶜ.CliqueFree (a + 1)) (hmp : HasBoundedMultiPathChromatic G t r) :
    G.chromaticNumber ≤ ((((a + t - 1) / t) * r : ℕ) : ℕ∞) := by
  sorry

theorem chromaticNumber_le_of_inducedPathFree {n : ℕ} (G : SimpleGraph (Fin n))
    (l w : ℕ) (hl : 2 ≤ l) (hw : 1 ≤ w)
    (hpf : IsInducedPathFree G l) (hcf : G.CliqueFree (w + 1)) :
    G.chromaticNumber ≤ (((l - 1) ^ (w - 1) : ℕ) : ℕ∞) := by
  sorry

theorem chromaticNumber_le_of_inducedPathFree_and_not_oddCycle {n : ℕ} (G : SimpleGraph (Fin n))
    (l k : ℕ) (hl : 2 ≤ l) (hk : 3 ≤ k)
    (hpf : IsInducedPathFree G l) (hno : ¬ HasHighChromaticOddCycle G k) :
    G.chromaticNumber ≤ (((l - 1) ^ (2 * (k / 2) - 1) : ℕ) : ℕ∞) := by
  sorry

end Erdos640

end
