import FlowTemporalMatrixBody
import FlowTemporalDenseBag

/-!
Date declarations resolve the factory before evaluating the field
bag. A named options binding is read only in the reject branch.
Regulation and resolution are checked before creating the payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalMove (cal policy Arguments Regulated)
open TemporalBoundary (Start source)
open TemporalMerge (OptionAt)
open GeneratorMeta (str)
variable {x : Start} {z : DateValue} {reject : Bool}

def args (strict : Bool) (r : Host) (e : Env) (reject : Bool) : Plan S :=
  if reject then choose fun j =>
    see strict e policy (.object j) <|
      before (fun w _ => OptionAt r.prior.base w j)
        (expect (TemporalWorld.checkAt 1 j (key "overflow") (str "reject")) ())
  else skip

theorem args_iff : Pass (args strict r e reject) w a t b ↔
    (∃ argv, Arguments strict r.prior e w i reject argv) ∧ t = w ∧ b = a := by
  cases reject with
  | false =>
    rw [args,ite_eq_right Bool.false_ne_true,skip_iff]
    exact ⟨fun eq => ⟨⟨_,.omitted⟩,eq⟩,And.right⟩
  | true =>
    rw [args,ite_eq_left rfl,choose_iff]
    constructor
    · rintro ⟨j,run⟩
      obtain ⟨ref,step⟩ := see_iff.mp run
      obtain ⟨held,last⟩ := before_iff.mp step
      obtain ⟨seen,eq⟩ := expect_iff.mp last
      obtain ⟨read,same⟩ := TemporalWorld.checkAt_iff.mp seen
      exact ⟨⟨_,.reject ref held read⟩,same.symm,eq⟩
    · rintro ⟨⟨argv,h⟩,rfl,rfl⟩
      cases h with
      | reject ref held read => exact ⟨_,see_iff.mpr ⟨ref,before_iff.mpr ⟨held,
          expect_iff.mpr ⟨TemporalWorld.checkAt_iff.mpr ⟨read,rfl⟩,rfl⟩⟩⟩⟩

def date (strict : Bool) (r : Host) (c : Context) (e : Env) (x : Start)
    (j : ObjectId) (z : DateValue) : Plan S :=
  resolve strict r.prior.root r.prior.factory c.p.factory <|
    before (fun _ _ =>
      (c.p.system = .iso ∧ source c.p x.fields .calendar = none) ∨
      (c.p.system ≠ .iso ∧ e.read (.script strict) cal = some (str c.p.system.name))) <|
    capture fun w _ =>
      seq (prepare r.prior.base (source c.p x.fields) w.heap.nodes.length) <|
        seq (args strict r e x.reject) <|
          choose fun q =>
            before (fun _ _ => Regulated c.p x q ∧
              (q.prepare c.p.system.eras c.p.kind).incomplete c.p.system.eras c.p.kind = false ∧
              Resolved (q.prepare c.p.system.eras c.p.kind) c.p.system c.p.kind z)
              (install r.prior.prototype c.p z j)

theorem date_iff : Pass (date strict r c e x j z) w a t b ↔
    TemporalMove.Made strict r.prior c e x w a j z t b := by
  rw [date,resolve_iff,before_iff,capture_iff,seq_iff]
  constructor
  · rintro ⟨method,cal,m,l,bag,after⟩
    obtain ⟨made,rfl⟩ := prepare_iff.mp bag
    obtain ⟨u,h,read,tail⟩ := seq_iff.mp after
    obtain ⟨⟨argv,arguments⟩,rfl,rfl⟩ := (args_iff (i:=w.heap.nodes.length)).mp read
    obtain ⟨q,endstep⟩ := choose_iff.mp tail
    obtain ⟨valid,last⟩ := before_iff.mp endstep
    obtain ⟨create,new,store⟩ := install_iff.mp last
    exact ⟨method,cal,⟨_,_,argv,made,arguments,create,new⟩,⟨q,valid⟩,store⟩
  · rintro ⟨method,cal,⟨i,m,argv,made,arguments,create,new⟩,⟨q,valid⟩,store⟩
    have id := made.made.2.1
    subst i
    exact ⟨method,cal,m,_,prepare_iff.mpr ⟨made,rfl⟩,seq_iff.mpr
      ⟨m,_,(args_iff (i:=w.heap.nodes.length)).mpr ⟨⟨argv,arguments⟩,rfl,rfl⟩,
       choose_iff.mpr ⟨q,before_iff.mpr ⟨valid,install_iff.mpr ⟨create,new,store⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalMatrixComposition
