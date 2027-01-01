import FlowTemporalBoundaryBody

/-!
Two declaration factories. Resolve the constructor or from path before
reading its arguments. Validate the calendar fields and rejection policy
before allocating the branded object and recording its calendar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Factory Policy source)
variable {x : Start} {opt : ObjectId} {reject : Bool}

abbrev Maker (α S : Type) := α → ObjectId → Plan S

def Creates (f : Maker α S) (old : Factory α S) : Prop :=
  ∀ x i w a t b, Pass (f x i) w a t b ↔ old x w a i t b

def construct (strict : Bool) (r : Host) : Maker Amount S :=
  fun d i =>
    resolve strict r.root r.duration (.ctor "Duration") <|
      before (fun _ _ => d = {months := d.months}) (duration r d i)

theorem construct_iff : Creates (S:=S) (construct strict r) (TemporalBoundary.construct strict r) := by
  intro d i w a t b
  rw [construct,resolve_iff,before_iff,duration_iff]
  exact Iff.rfl

def policy (r : Host) (opt : ObjectId) (reject : Bool) (rest : Plan S) : Plan S :=
  if reject then before (fun w _ => TemporalMerge.OptionAt r.base w opt)
    (seq (expect (TemporalWorld.checkAt 1 opt (key "overflow") (str "reject")) ()) rest)
  else rest

theorem policy_iff {rest : Plan S} :
    Pass (policy r opt reject rest) w a t b ↔ (∃ args, Policy r w i opt reject args) ∧ Pass rest w a t b := by
  cases reject with
  | false =>
    rw [policy,ite_eq_right Bool.false_ne_true]
    exact ⟨fun ran => ⟨⟨_,.omitted⟩,ran⟩,And.right⟩
  | true =>
    rw [policy,ite_eq_left rfl,before_iff,seq_iff]
    constructor
    · rintro ⟨ready,m,l,read,last⟩
      obtain ⟨step,rfl⟩ := expect_iff.mp read
      obtain ⟨get,rfl⟩ := TemporalWorld.checkAt_iff.mp step
      exact ⟨⟨_,.specified ready get⟩,last⟩
    · rintro ⟨⟨_,arg⟩,last⟩
      cases arg with
      | specified ready get =>
        exact ⟨ready,_,_,expect_iff.mpr ⟨TemporalWorld.checkAt_iff.mpr ⟨get,rfl⟩,rfl⟩,last⟩

def create (r : Host) (p : Params) (x : Start) (j : ObjectId) : Plan S :=
  match createDate p.system p.kind x.fields with
  | none => abort
  | some v => before (fun _ _ => v.place.day = 1) <|
      before (fun _ _ => Regulated (x.fields.prepare p.system.eras p.kind)
        p.system p.kind x.reject (.normal v)) (install r.prototype p v j)

theorem create_iff : Pass (create r p x j) w a t b ↔
    ∃ v, createDate p.system p.kind x.fields = some v ∧ v.place.day = 1 ∧
      Regulated (x.fields.prepare p.system.eras p.kind) p.system p.kind x.reject (.normal v) ∧
      w.create r.prototype (v.payload p.kind) = some (j,t) ∧
      World.Created w r.prototype (v.payload p.kind) j t ∧ b = TemporalMerge.put a j p.system := by
  rw [create]
  cases start : createDate p.system p.kind x.fields with
  | none =>
    rw [abort_iff]
    exact ⟨False.elim,fun ⟨_,hit,_⟩ => nomatch hit⟩
  | some v =>
    rw [before_iff,before_iff,install_iff]
    constructor
    · exact fun h => ⟨v,rfl,h⟩
    · rintro ⟨_,eq,h⟩; cases eq; exact h

def fromDate (strict : Bool) (r : Host) (p : Params) (opt : ObjectId) : Maker Start S :=
  fun x j => resolve strict r.root r.factory p.factory <|
    capture fun w _ =>
      seq (prepare r.base (source p x.fields) w.heap.nodes.length)
        (policy r opt x.reject (create r p x j))

theorem fromDate_iff :
    Creates (S:=S) (fromDate strict r p opt) (TemporalBoundary.fromDate strict r p opt) := by
  intro x j w a t b
  rw [fromDate,resolve_iff,capture_iff,seq_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m,l,alloc,last⟩
    obtain ⟨made,rfl⟩ := prepare_iff.mp alloc
    obtain ⟨⟨args,seen⟩,ran⟩ := (policy_iff (i:=w.heap.nodes.length)).mp last
    obtain ⟨v,fresh⟩ := create_iff.mp ran
    exact ⟨_,m,args,v,made,seen,fresh⟩
  · rintro ⟨i,m,args,v,made,seen,fresh⟩
    have eq := made.made.2.1
    subst i
    exact ⟨m,_,prepare_iff.mpr ⟨made,rfl⟩,(policy_iff (i:=w.heap.nodes.length)).mpr
      ⟨⟨args,seen⟩,create_iff.mpr ⟨v,fresh⟩⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
