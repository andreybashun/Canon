/-
Copyright (c) 2026 Andrey Bashun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.FixedPoints

/-! ARH-META M1–M2 pilot. Complete lattices are a sufficient concrete model,
not the general definition of canon. No finite termination, physical adequacy,
quantitative SS bound or admission is claimed. Pending machine check. -/

namespace Canon.Meta
open Function OmegaCompletePartialOrder
noncomputable section
universe u v w
variable {A : Type u} {X : Type v} {Y : Type w}

def parameterized [Preorder A] [CompleteLattice X]
    (f : A →o (X →o X)) : A →o X :=
  OrderHom.lfp.comp f

theorem T_META_FIXED [Preorder A] [CompleteLattice X]
    (f : A →o (X →o X)) (a : A) :
    f a (parameterized f a) = parameterized f a :=
  (f a).map_lfp

theorem T_META_LEAST [Preorder A] [CompleteLattice X]
    (f : A →o (X →o X)) (a : A) (x : X)
    (hx : f a x ≤ x) : parameterized f a ≤ x :=
  (f a).lfp_le hx

theorem T_META_PARAM_MONO [Preorder A] [CompleteLattice X]
    (f : A →o (X →o X)) : Monotone (parameterized f) :=
  (parameterized f).monotone

theorem T_META_KLEENE [CompleteLattice X] (f : X →o X)
    (hf : ωScottContinuous f) : f.lfp = ⨆ n, f^[n] ⊥ := by
  first
  | exact fixedPoints.lfp_eq_sSup_iterate f hf
  | exact Function.fixedPoints.lfp_eq_sSup_iterate f hf

/-- Order enclosure only: no quantitative width is asserted. -/
theorem T_META_ORDER_ENCLOSURE [CompleteLattice X]
    (lo ref hi : X →o X) (hl : lo ≤ ref) (hu : ref ≤ hi) :
    lo.lfp ≤ ref.lfp ∧ ref.lfp ≤ hi.lfp :=
  ⟨OrderHom.lfp.monotone hl, OrderHom.lfp.monotone hu⟩

def approx [CompleteLattice X] (f : X →o X) : Nat → X
  | 0 => ⊥
  | n + 1 => f (approx f n)

theorem T_META_APPROX_LE [CompleteLattice X] (f : X →o X) (n : Nat) :
    approx f n ≤ f.lfp := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    change f (approx f n) ≤ f.lfp
    calc
      f (approx f n) ≤ f f.lfp := f.monotone ih
      _ = f.lfp := f.map_lfp

theorem T_META_BRACKET [CompleteLattice X] (f : X →o X)
    (n : Nat) (upper : X) (h : f upper ≤ upper) :
    approx f n ≤ f.lfp ∧ f.lfp ≤ upper :=
  ⟨T_META_APPROX_LE f n, f.lfp_le h⟩

section Bekic
variable [CompleteLattice X] [CompleteLattice Y]

def sliceY (g : X × Y →o Y) (x : X) : Y →o Y where
  toFun y := g (x, y)
  monotone' := fun _ _ h => g.monotone ⟨le_rfl, h⟩

def inner (g : X × Y →o Y) : X →o Y where
  toFun x := (sliceY g x).lfp
  monotone' := by
    intro x x' hx
    apply OrderHom.lfp.monotone
    intro y
    exact g.monotone ⟨hx, le_rfl⟩

def outer (f : X × Y →o X) (g : X × Y →o Y) : X →o X where
  toFun x := f (x, inner g x)
  monotone' := fun _ _ h => f.monotone ⟨h, (inner g).monotone h⟩

def joint (f : X × Y →o X) (g : X × Y →o Y) : X × Y →o X × Y where
  toFun z := (f z, g z)
  monotone' := fun _ _ h => ⟨f.monotone h, g.monotone h⟩

/-- Bekić on complete lattices. No physical-loop admissibility follows. -/
theorem T_META_BEKIC (f : X × Y →o X) (g : X × Y →o Y) :
    (joint f g).lfp = ((outer f g).lfp, inner g (outer f g).lfp) := by
  let x := (outer f g).lfp
  let y := inner g x
  change (joint f g).lfp = (x, y)
  have hx : f (x, y) = x := (outer f g).map_lfp
  have hy : g (x, y) = y := (sliceY g x).map_lfp
  apply le_antisymm
  · apply (joint f g).lfp_le_fixed
    change (f (x, y), g (x, y)) = (x, y)
    rw [hx, hy]
  · let z := (joint f g).lfp
    change (x, y) ≤ z
    have hz : (f z, g z) = z := (joint f g).map_lfp
    have hzX : f z = z.1 := congrArg Prod.fst hz
    have hzY : g z = z.2 := congrArg Prod.snd hz
    have hinner : inner g z.1 ≤ z.2 := by
      change (sliceY g z.1).lfp ≤ z.2
      apply (sliceY g z.1).lfp_le
      change g (z.1, z.2) ≤ z.2
      exact hzY.le
    have houter : x ≤ z.1 := by
      apply (outer f g).lfp_le
      change f (z.1, inner g z.1) ≤ z.1
      calc
        f (z.1, inner g z.1) ≤ f z := f.monotone ⟨le_rfl, hinner⟩
        _ = z.1 := hzX
    exact ⟨houter, ((inner g).monotone houter).trans hinner⟩
end Bekic

/-- All identity points are fixed; only bottom is least. -/
theorem T_META_ID_LFP [CompleteLattice X] : (OrderHom.id : X →o X).lfp = ⊥ := by
  apply le_antisymm
  · exact (OrderHom.id : X →o X).lfp_le (show (⊥ : X) ≤ ⊥ from le_rfl)
  · exact bot_le

#print axioms T_META_FIXED
#print axioms T_META_LEAST
#print axioms T_META_PARAM_MONO
#print axioms T_META_KLEENE
#print axioms T_META_ORDER_ENCLOSURE
#print axioms T_META_APPROX_LE
#print axioms T_META_BRACKET
#print axioms T_META_BEKIC
#print axioms T_META_ID_LFP

end
end Canon.Meta
