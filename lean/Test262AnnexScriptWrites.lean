import Test262AnnexScriptKeep

/-!
A top-level function wins at instantiation, even when its declaration occurs at the end. Later block copies and actual var initializers are the only dynamic writers of f. The final value prediction covers arbitrary finite command sequences, preserving data descriptor attributes and the caller/global split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

open AnnexBarrier (Cell)

inductive ValueAt where
  | primitive (v : V)
  | function (r : V)

def ValueAt.atCell (home : Home) (s : State) : ValueAt → Prop
  | .primitive v => Cell home .f s (some v)
  | .function r => ∃ i, Cell home .f s (some (.object i)) ∧ Saved s i r

def initial : AnnexEval.Ordinary → ValueAt
  | .function r => .function r.value
  | _ => .primitive .undef

def update (old : ValueAt) : Command → ValueAt
  | .variableF n => .primitive (num n)
  | .block b => .function b.result.value
  | _ => old

def final (code : Code) := code.foldl update (initial (AnnexEval.ordinary code))

theorem written (had : Cell home .f s (some old))
    (ok : AnnexEval.write home .f v s = some t) : Cell home .f t (some v) := by
  cases home with
  | caller =>
    obtain ⟨newF,g⟩ := AnnexEval.local_written ok
    exact ⟨newF,by rw [g];exact had.2⟩
  | global =>
    obtain ⟨_,_,_,oldF,newF,l⟩ := (AnnexEval.global_written ok).2
    have prior : s.globals.own (key Name.f.spelling) = some (.data old true true false) := had.1
    cases prior.symm.trans oldF
    exact ⟨newF,by rw [l];exact had.2⟩

theorem installed_value (had : Cell home .f s (some old)) (ok : Installed home b s t) :
    ValueAt.atCell home t (.function b.value) :=
  ⟨_,written (s := (allocate s b).2) (old := old) had ok.frame,installed ok⟩

theorem skipped (notNeeded : AnnexEval.need decl .f = false)
    (original : Cell home .f s none) (h : AnnexEval.Aliases decl home false xs s t) :
    Cell home .f t none := by
  induction h with
  | nil => exact original
  | skip _ _ ih => exact ih original
  | @accept x _ _ _ _ yes change _ ih =>
    have different : Name.f ≠ x := by
      rintro rfl
      cases notNeeded.symm.trans yes
    exact ih (original.other different change)

theorem entry (original : Cell home .f s none) (h : Instantiated home false body s t)
    (declared : Name.f ∈ AnnexEval.legacy body) :
    (initial (AnnexEval.ordinary body)).atCell home t := by
  obtain ⟨u,aliases,explicit⟩ := h
  cases e : AnnexEval.ordinary body with
  | absent =>
    rw [e] at aliases explicit
    cases explicit
    have cell := original.initialized aliases
    rw [ite_eq_left declared] at cell
    exact cell
  | variableName =>
    rw [e] at aliases explicit
    exact (skipped rfl original aliases).created explicit
  | function result =>
    rw [e] at aliases explicit
    obtain ⟨_,_,ensured,made⟩ := (AnnexEval.functions_precede ..).mp explicit
    exact installed_value ((skipped rfl original aliases).created ensured) made

theorem different (x : Name) (slot : Slot) : key x.spelling ≠ key slot.spelling := by
  cases x <;> cases slot <;> decide

theorem snapshot_preserved (old : Cell home x s v)
    (ok : AnnexEval.save a slot s = some (value,t)) : Cell home x t v := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,change,eq⟩ := unpack rest
  obtain ⟨_,_,_,_,rfl⟩ := AnnexEval.overwrite_iff.mp change
  cases eq
  cases home with
  | caller => exact ⟨old.1,(Objects.Object.own_put_other _ (different x slot) _).trans old.2⟩
  | global => exact ⟨(Objects.Object.own_put_other _ (different x slot) _).trans old.1,old.2⟩

theorem ValueAt.present (h : atCell home s w) : ∃ v, Cell home .f s (some v) := by
  cases w with
  | primitive v => exact ⟨v,h⟩
  | function r =>
    obtain ⟨_,cell,_⟩ := h
    exact ⟨_,cell⟩

theorem advance (h : ValueAt.atCell home s w) (op : Step home s c out) :
    (update w c).atCell home out.2 := by
  obtain ⟨_,cell⟩ := ValueAt.present h
  cases op with
  | block _ installedHere => exact installed_value cell installedHere
  | assign change => exact written cell change
  | declaration => exact h
  | check => exact h
  | capture change =>
    cases w with
    | primitive => exact snapshot_preserved h change
    | function =>
      obtain ⟨i,stored,fn⟩ := h
      exact ⟨i,snapshot_preserved stored change,fn.step (.capture change)⟩

theorem sequence (steps : Trace home body prior s out) (h : ValueAt.atCell home s w) :
    (body.foldl update w).atCell home out.2 := by
  induction steps generalizing w with
  | nil => exact h
  | cons a _ ih => exact ih (advance h a)

theorem outcome (original : Cell home .f s none) (h : Instantiated home false body s t)
    (declared : Name.f ∈ AnnexEval.legacy body) (done : Trace home body prior t out) :
    (final body).atCell home out.2 :=
  sequence done (entry original h declared)

end JsProof.Test262.AnnexScript
