import FlowTemporalMatrixReturn

/-!
Evaluate the receiver and member before the second argument and option
value. The message is evaluated after the date call and before checking
the helper arguments. The inverse shift is a separate proof obligation.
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

open Values (Text)
open TemporalDistance (method)
variable {x : Case} {message : Text}

def withMessage (r : Host) (c : Context) (s : Slot) (x : Case) (strict : Bool) (e : Env)
    (msg : Message) (message : Text) : Plan S :=
  TemporalDense.compare
    (seq (raw r c s.left s.right s.first s.second x.call x.expected)
      (see strict e (key "descr") (.primitive (.text s.row.description))
        (check fun _ _ => message = msg.text s.row.description x.largest)))
    x.expected.duration x.call.args

theorem withMessage_iff :
    Pass (withMessage r c s x strict e msg message) w a t b ↔
      TemporalDistance.Returns r c s.left s.right s.first s.second w a x.call x.expected t b ∧
      e.read (.script strict) (key "descr") = some (.primitive (.text s.row.description)) ∧
      message = msg.text s.row.description x.largest := by
  rw [withMessage,compare_iff,seq_iff,← invoke_iff,invoke,compare_iff]
  constructor
  · rintro ⟨⟨m,l,ran,last⟩,helper⟩
    obtain ⟨read,after⟩ := see_iff.mp last
    obtain ⟨eq,rfl,rfl⟩ := check_iff.mp after
    exact ⟨⟨ran,helper⟩,read,eq⟩
  · rintro ⟨⟨ran,helper⟩,read,eq⟩
    exact ⟨⟨t,b,ran,see_iff.mpr ⟨read,check_iff.mpr ⟨eq,rfl,rfl⟩⟩⟩,helper⟩

def call (strict : Bool) (r : Host) (c : Context) (s : Slot) (e f : Env) (x : Case)
    (msg : Message) (message : Text) : Plan S :=
  see strict e (key "one") (.object s.left) <|
  probe s.left (key (method c.sub)) (.object (r.member c.sub)) <|
  resolve strict r.root (r.member c.sub) (.method c.p.kind.family.name true (method c.sub)) <|
  before (fun _ _ => r.calls (r.member c.sub) = true) <|
  see strict e (key "two") (.object s.right) <|
  see strict f (key "largestUnit") (.primitive (.text x.largest)) <|
  seq (withMessage r c s x strict e msg message) <|
    after (recover c.p s.first s.second x.expected c.sub)
      fun _ _ => c.p.kind = .yearMonth → x.expected.days = 0 ∧ x.expected.weeks = 0

theorem call_iff :
    Pass (call strict r c s e f x msg message) w a t b ↔
      TemporalMatrix.Called strict r c s e f w a x msg message t b := by
  rw [call,see_iff,probe_iff,resolve_iff,before_iff,see_iff,see_iff,seq_iff]
  constructor
  · rintro ⟨one,lookup,resolved,fn,two,unit,m,l,ran,last⟩
    obtain ⟨back,month⟩ := after_iff.mp last
    obtain ⟨inverse,rfl,rfl⟩ := recover_iff.mp back
    obtain ⟨invoked,desc,eq⟩ := withMessage_iff.mp ran
    exact ⟨one,lookup,resolved,fn,two,unit,invoked,inverse,month,desc,eq⟩
  · rintro ⟨one,lookup,resolved,fn,two,unit,invoked,inverse,month,desc,eq⟩
    exact ⟨one,lookup,resolved,fn,two,unit,t,b,withMessage_iff.mpr ⟨invoked,desc,eq⟩,
      after_iff.mpr ⟨recover_iff.mpr ⟨inverse,rfl,rfl⟩,month⟩⟩

end JsProof.Test262.TemporalMatrixComposition
