module

public import Mathlib.Order.Minimal

public section

variable {α : Type*} {r : α → α → Prop} {P : α → Prop} {x y : α}

@[expose]
def MinimalWith (r : α → α → Prop) (P : α → Prop) (x : α) : Prop :=
  @Minimal α ⟨r⟩ P x

lemma MinimalWith.prop (h : MinimalWith r P x) : P x := h.1

lemma MinimalWith.rel_of_rel (h : MinimalWith r P x) (hy : P y) (hyx : r y x) : r x y :=
  h.2 hy hyx

lemma MinimalWith.eq_of_rel [Std.Antisymm r] (h : MinimalWith r P x) (hy : P y) (hyx : r y x) :
    x = y :=
  Std.Antisymm.antisymm _ _ (h.rel_of_rel hy hyx) hyx

@[simp]
lemma minimalWith_le_iff [LE α] : MinimalWith (· ≤ ·) P x ↔ Minimal P x :=
  Iff.rfl
