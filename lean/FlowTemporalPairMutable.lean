import FlowTemporalPairRows

/-!
Reserve kind-specific cells. Each iterator value is followed by an
actual lexical initialization or assignment before the next value
is requested. Any mismatch in pattern and value lengths is blocked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair
open TemporalMoveComposition (declare declare_iff)
variable {decls : List (Key × TopLevel.Kind)}

def reserve (strict : Bool) (ds : List (Key × TopLevel.Kind)) : TemporalPlans.Code Env Unit :=
  Flow.Series.compile (fun q => declare strict q.2 q.1) ds

theorem reserve_iff :
    TemporalPlans.Trace (reserve strict decls) e () g ↔ Locals.Opens strict e decls g := by
  induction decls generalizing e with
  | nil =>
    rw [reserve,TemporalPlans.trace_iff,Flow.Series.empty]
    exact ⟨fun h => by cases h; exact .done,fun h => by cases h; rfl⟩
  | cons item ds ih =>
    obtain ⟨key,kind⟩ := item
    rw [reserve,TemporalPlans.trace_iff,Flow.Series.cons]
    constructor
    · rintro ⟨f,one,rest⟩
      exact .next (declare_iff.mp (TemporalPlans.trace_iff.mpr one))
        (ih.mp (TemporalPlans.trace_iff.mpr rest))
    · intro h
      cases h with
      | next one rest =>
        exact ⟨_,TemporalPlans.trace_iff.mp (declare_iff.mpr one),
          TemporalPlans.trace_iff.mp (ih.mpr rest)⟩

def gather (strict first : Bool) (r : Host) (i : ObjectId) :
    Nat → Env → List Key → List V → Env → Plan S
  | _,e,[],[],g => check fun _ _ => e = g
  | n,e,k::ks,v::vs,g =>
    seq (next r.prior i n (some v)) <|
      match Locals.write strict first e k v with
      | none => abort
      | some f => gather strict first r i (n+1) f ks vs g
  | _,_,[],_::_,_ => abort
  | _,_,_::_,[],_ => abort

theorem gather_iff :
    Pass (gather strict first r i n e ks vs g) w a t b ↔
    Locals.Steps strict first r i n w e ks vs t g ∧ b = a := by
  induction ks generalizing vs e n w a with
  | nil =>
    cases vs
    · rw [gather,check_iff]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨.done,rfl⟩
      · rintro ⟨h,rfl⟩; cases h; exact ⟨rfl,rfl,rfl⟩
    · rw [gather,abort_iff];exact ⟨False.elim,fun h => by cases h.1⟩
  | cons k ks ih =>
    cases vs with
    | nil => rw [gather,abort_iff];exact ⟨False.elim,fun h => by cases h.1⟩
    | cons value vs =>
      rw [gather,seq_iff]
      constructor
      · rintro ⟨u,l,read,rest⟩
        obtain ⟨yes,rfl⟩ := yield_iff.mp read
        cases h : Locals.write strict first e k value with
        | none => rw [h] at rest; exact False.elim (abort_iff.mp rest)
        | some f =>
          rw [h] at rest
          obtain ⟨tail,eq⟩ := ih.mp rest
          exact ⟨.next yes h tail,eq⟩
      · rintro ⟨h,eq⟩
        cases h with
        | next yes write tail =>
          refine ⟨_,_,yield_iff.mpr ⟨yes,rfl⟩,?_⟩
          rw [write]; exact ih.mpr ⟨tail,eq⟩

end JsProof.Test262.TemporalPairComposition
