import Test262TemporalInfinityLoop

/-!
Every invocation starts after all preceding assertions have finished.
The result includes a concrete execution and a proof for every heap
satisfying the named intrinsic and prototype assumptions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}
  {p : Program} {j : ObjectId} {sym : SymbolId} {u : World S} {sign : Sign}
  {a : Trial} {opt : Option Text} {strict : Bool}

def signs : List Sign := [.pos,.neg]
def signValue (s : Sign) : V := .primitive (.number s.number)
def nameValue (k : Part) : V := .primitive (.text (ascii k.name))
def choiceValue : Option Text → V
  | none => .undef
  | some x => .primitive (.text x)

def Batch (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i j : ObjectId)
    (s : Sign) (k : Part) (opt : Option Text) (w t : World S) :=
  Sequence (Attempt strict r sym p i j k s opt) (trials p.site) w t

def Choices (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i j : ObjectId)
    (s : Sign) (k : Part) (w t : World S) :=
  Loop r p.options choiceValue (Batch strict r sym p i j s k) p.variants w t

def Keys (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i j : ObjectId)
    (s : Sign) (w t : World S) :=
  Loop r p.computed nameValue (Choices strict r sym p i j s) p.keys w t

def Executed (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (w t : World S) :=
  ∃ i j u, Setup r p w i j u ∧ Context r sym p i j u ∧
    ForEach r signValue (Keys strict r sym p i j) signs u t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (sym : SymbolId) (w : World S),
    Initial r sym p w → ∃ t, Executed strict r sym p w t

theorem keys (strict : Bool) (ok : Checked p) (h : Context r sym p i j w) :
    Along (Keys strict r sym p i j) signs w := by
  have size := of_decide_eq_true ok.bounded
  intro sign _ u wu
  apply loop _ _ _ _ size.1
  intro k mem z uz
  apply loop _ _ _ _ size.2.1
  intro x _ y zy
  apply sequenceAt _ 0
  intro a member d yd
  have wd := World.append wu (World.append uz (World.append zy yd))
  exact attempt strict (h.preserved wd) ok sign mem x member

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r sym w start
  obtain ⟨i,j,u,init,ctx,wu⟩ := setup start h
  obtain ⟨t,run,ut⟩ := loop r true signValue (keys strict h ctx) (by decide)
  exact ⟨t,i,j,u,init,ctx,run,World.append wu ut⟩

open TemporalInvalid.Example in
theorem realized (h : Verified strict p) :
    ∃ r sym, ∃ w t : World Unit, Initial r sym p w ∧ Executed strict r sym p w t := by
  have start : Initial realm 0 p (world p.site) :=
    ⟨live _,⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,rfl⟩⟩
  obtain ⟨t,run⟩ := h.2 Unit _ _ _ start
  exact ⟨_,_,_,t,start,run⟩

end JsProof.Test262.TemporalInfinity
