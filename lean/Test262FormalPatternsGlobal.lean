import Test262FormalPatternsBind

/-!
Install every surviving declaration in source order. The resulting global object and all allocated functions are shared. The rightmost declaration of each name supplies its final arity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

open FunctionResolution.Last (select)
open TopLevel (varProperty)

def excludes (k : Key) : List Declaration → Bool
  | [] => true
  | (x,_)::tail => decide (key x ≠ k) && excludes k tail

def compatible : List Declaration → Bool
  | [] => true
  | (x,_)::tail => excludes (key x) tail && compatible tail

def reserve (o : Object) (ds : List Declaration) :=
  ∀ x p, (x,p) ∈ ds → o.own (key x) = none

theorem excluded {x : String} {p : Params} {k : Key} {ds : List Declaration}
    (ok : excludes k ds = true) (mem : (x,p) ∈ ds) : key x ≠ k := by
  induction ds with
  | nil => cases mem
  | cons d ds ih =>
    obtain ⟨name,ps⟩ := d
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases mem with
    | head => exact of_decide_eq_true head
    | tail _ h => exact ih rest h

theorem reserved (o : Object) (i : Nat) {x : String} {p : Params} {ds : List Declaration}
    (openSlots : reserve o ((x,p)::ds)) (unique : excludes (key x) ds = true) :
    reserve (install o (key x) i) ds := by
  intro y q mem
  exact (separated o _ i (excluded unique mem)).trans (openSlots y q (.tail _ mem))

inductive Instantiated : Store → Object → List Declaration → Store → Object → Prop where
  | done : Instantiated h o [] h o
  | next : Step h o x p t w → Instantiated t w ds u b →
      Instantiated h o ((x,p)::ds) u b

theorem keep {h o t w u b} (first : Remain h o t w) (last : Remain t w u b) :
    Remain h o u b :=
  ⟨fun i v ne hit => last.1 _ _ ne (first.1 i v ne hit),
   fun k d old => last.2 _ _ (first.2 k d old)⟩

theorem saved {h o t w x p} (earlier : Saved h o x p) (later : Remain h o t w) :
    Saved t w x p := by
  obtain ⟨i,ne,ne',proto,fn,slot⟩ := earlier
  exact ⟨i,ne,ne',later.1 _ _ ne proto,later.1 _ _ ne' fn,later.2 _ _ slot⟩

theorem built {h : Store} {o : Object} {ds : List Declaration}
    (live : h.node root = some o) (ext : o.extensible = true)
    (openSlots : reserve o ds) (ok : compatible ds = true) :
    ∃ t w, Instantiated h o ds t w ∧ t.node root = some w ∧ Remain h o t w ∧
      ∀ x p, (x,p) ∈ ds → Saved t w x p := by
  induction ds generalizing h o with
  | nil =>
    exact ⟨h,o,.done,live,⟨fun _ _ _ old => old,fun _ _ old => old⟩,
      fun _ _ empty => nomatch empty⟩
  | cons d ds ih =>
    obtain ⟨x,p⟩ := d
    obtain ⟨sep,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨step,kept,slot⟩ := save live ext (openSlots _ _ (.head _)) p
    obtain ⟨t,w,made,final,more,all⟩ :=
      ih step.2.2.2.2.2.2 ext (reserved _ _ openSlots sep) good
    refine ⟨t,w,.next step made,final,keep kept more,?_⟩
    intro y q mem
    cases mem with
    | head => exact saved slot more
    | tail _ seen => exact all _ _ seen

def Visible (h : Store) (o : Object) (x : String) (p : Params) :=
  ∃ i, h.node i = some (FunctionNew.ordinaryPrototype (i+1)) ∧
    h.node (i+1) = some (FunctionNew.ordinaryFunction x p.count i) ∧
    o.own (key x) = some (varProperty (.object (i+1))) ∧
    Get deny h root (key x) (.object root) 1 (.normal (.object (i+1)),h) ∧
    Get deny h (i+1) (key "length") (.object (i+1)) 1 (.normal (num p.count),h) ∧
    Get deny h (i+1) (key "name") (.object (i+1)) 1 (.normal (GeneratorMeta.str x),h) ∧
    Get deny h (i+1) (key "prototype") (.object (i+1)) 1 (.normal (.object i),h) ∧
    Get deny h i (key "constructor") (.object i) 1 (.normal (.object (i+1)),h)

theorem visible {h : Store} {o : Object} {x p}
    (global : h.node root = some o) (sound : Saved h o x p) : Visible h o x p := by
  obtain ⟨i,_,_,proto,fn,slot⟩ := sound
  obtain ⟨ctor,parent,len,name⟩ := FunctionNew.metadata (i+1) x p.count i
  exact ⟨i,proto,fn,slot,⟨_,.own global slot,.data⟩,⟨_,.own fn len,.data⟩,
    ⟨_,.own fn name,.data⟩,⟨_,.own fn parent,.data⟩,⟨_,.own proto ctor,.data⟩⟩

def empty : Object := {prototype := some 0}

def Initialized (ds : List Declaration) :=
  ∃ t w, Instantiated start empty (winners ds) t w ∧ t.node root = some w ∧
    Remain start empty t w ∧
    ∀ x p, select x ds = some p → Visible t w x p ∧ GeneratorArity.Expected p.project p.count

theorem initialized (ok : compatible (winners ds) = true) : Initialized ds := by
  obtain ⟨h,o,steps,live,kept,all⟩ := built (show start.node root = some empty from rfl)
    rfl (fun _ _ _ => rfl) ok
  exact ⟨h,o,steps,live,kept,fun x p hit =>
    ⟨visible live (all _ _ (chosen.mpr hit)),counted p⟩⟩

end JsProof.Test262.FormalPatterns
