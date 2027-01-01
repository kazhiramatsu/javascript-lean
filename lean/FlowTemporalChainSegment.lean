import FlowTemporalChainChange

/-!
The loop body carries the previous result's object identity, date
and lexical environment. Retain these final operands to support a
split after any prefix. Existential projection gives the former Runs
relation, including the zero-update case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

def segment (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (original : DateValue)
    (src : ObjectId) :
    List Assertion → ObjectId → DateValue → Env → ObjectId → DateValue → Env → Plan S
  | [],id,v,e,j,z,f => check fun _ _ => j = id ∧ z = v ∧ f = e
  | x :: xs,id,v,e,j,z,f =>
    choose fun k => choose fun y => choose fun g =>
      seq (step strict r p original src x id v e k y g)
        (segment strict r p original src xs k y g j z f)

theorem segment_append :
    Pass (segment strict r p original src (xs ++ ys) id v e j z f) w a t b ↔
    ∃ k y g m l,
      Pass (segment strict r p original src xs id v e k y g) w a m l ∧
      Pass (segment strict r p original src ys k y g j z f) m l t b := by
  induction xs generalizing id v e w a with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun ran => ⟨id,v,e,w,a,check_iff.mpr ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩,ran⟩
    · rintro ⟨k,y,g,m,l,first,more⟩
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := check_iff.mp first
      exact more
  | cons x xs ih =>
    rw [List.cons_append,segment,choose_iff]
    constructor
    · rintro ⟨i,ran⟩
      obtain ⟨u,ran⟩ := choose_iff.mp ran
      obtain ⟨h,ran⟩ := choose_iff.mp ran
      obtain ⟨d,s,act,tail⟩ := seq_iff.mp ran
      obtain ⟨k,y,g,m,l,first,last⟩ := ih.mp tail
      exact ⟨k,y,g,m,l,choose_iff.mpr ⟨i,choose_iff.mpr ⟨u,choose_iff.mpr
        ⟨h,seq_iff.mpr ⟨d,s,act,first⟩⟩⟩⟩,last⟩
    · rintro ⟨k,y,g,m,l,first,last⟩
      obtain ⟨i,ran⟩ := choose_iff.mp first
      obtain ⟨u,ran⟩ := choose_iff.mp ran
      obtain ⟨h,ran⟩ := choose_iff.mp ran
      obtain ⟨d,s,act,tail⟩ := seq_iff.mp ran
      exact ⟨i,choose_iff.mpr ⟨u,choose_iff.mpr ⟨h,seq_iff.mpr
        ⟨d,s,act,ih.mpr ⟨k,y,g,m,l,tail,last⟩⟩⟩⟩⟩

def steps (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (original : DateValue)
    (src : ObjectId) (xs : List Assertion) (id : ObjectId) (v : DateValue)
    (e f : Env) : Plan S :=
  choose fun j => choose fun z => segment strict r p original src xs id v e j z f

theorem steps_iff :
    Pass (steps strict r p original src xs id v e f) w a t b ↔
      TemporalChain.Runs strict r p original src xs id v e w a f t b := by
  induction xs generalizing id v e w a with
  | nil =>
    constructor
    · intro ran
      obtain ⟨j,more⟩ := choose_iff.mp ran
      obtain ⟨z,zero⟩ := choose_iff.mp more
      obtain ⟨⟨_,_,rfl⟩,rfl,rfl⟩ := check_iff.mp zero
      exact .done
    · intro ok
      cases ok
      exact choose_iff.mpr ⟨_,choose_iff.mpr ⟨_,check_iff.mpr ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩⟩⟩
  | cons x xs ih =>
    constructor
    · intro ran
      obtain ⟨j,more⟩ := choose_iff.mp ran
      obtain ⟨z,first⟩ := choose_iff.mp more
      obtain ⟨k,first⟩ := choose_iff.mp first
      obtain ⟨y,first⟩ := choose_iff.mp first
      obtain ⟨g,first⟩ := choose_iff.mp first
      obtain ⟨m,l,act,last⟩ := seq_iff.mp first
      obtain ⟨call,write,source,read,checked,rfl⟩ := step_iff.mp act
      exact .more call write source read checked (ih.mp
        (choose_iff.mpr ⟨j,choose_iff.mpr ⟨z,last⟩⟩))
    · intro ok
      cases ok with
      | more call write source read checked tail =>
        obtain ⟨j,more⟩ := choose_iff.mp (ih.mpr tail)
        obtain ⟨z,last⟩ := choose_iff.mp more
        exact choose_iff.mpr ⟨j,choose_iff.mpr ⟨z,choose_iff.mpr ⟨_,choose_iff.mpr
          ⟨_,choose_iff.mpr ⟨_,seq_iff.mpr ⟨_,_,step_iff.mpr
            ⟨call,write,source,read,checked,rfl⟩,last⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalChainComposition
