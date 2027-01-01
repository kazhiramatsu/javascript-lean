import FlowTemporalStringOptionReads

/-!
Connect the real option slot to the helper projection. The helper
assigns fixed local identities to objects and symbols. Primitive inputs
are unchanged. It executes ToString with the callback's event log in
that projected realm, then passes the completion and actual log to the
continuation. Only the projection has its own identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

abbrev ConversionResult := Objects.Completion Text × List CoerceOption.Event

def rebase (s : Sample) (x : V) : V :=
  match s,x with
  | .symbol, .symbol _ => .symbol 2
  | .plain, .object _ => .object 1
  | .observer, .object _ => .object 2
  | _,_ => x

theorem rebase_value (given : Supplied r w s x t) : rebase s x = s.value := by
  cases given <;> rfl

theorem rebase_field (given : Supplied r w s x t) (bag : CoerceOption.Bag) (k : Field) :
    rebase s (item bag x k) = readValue bag s k := by
  by_cases h : k = bag.field
  · rw [item,readValue,ite_eq_left h,ite_eq_left h,rebase_value given]
  · rw [item,readValue,ite_eq_right h,ite_eq_right h]
    cases bag.fixed k <;> cases s <;> rfl

def perform (p : TemporalStringOption.Program) (s : Sample) (x : V) : Code S ConversionResult :=
  match Strings.toText ops (realm (literal p.bag s) p.reply) (rebase s x) with
  | none => .blocked "unsupported option conversion"
  | some (ret,after) => .done (ret,after.extra.events)

theorem perform_iff {result : ConversionResult} (ok : Strings.allowed p.reply = true)
    (source : rebase s x = s.value) :
    Flow.Runs sys (perform p s x) w result t ↔
      Effects p.bag p.reply s ∧ (s.completion p.reply,s.trace) = result ∧ w = t := by
  rw [perform,source,CoerceOption.run _ _ ok]
  exact Flow.Runs.done_iff.trans (and_iff_right (effects _ ok _)).symm

def convert (p : TemporalStringOption.Program) (s : Sample) (j : ObjectId) (x : V) :
    Code S ConversionResult :=
  seq (beforeReads p j x p.plan.before) <|
    (TemporalWorld.lookup 2 j (CoerceOption.key p.bag.field)).bind (perform p s)

theorem convert_iff {next : ConversionResult → Code S Unit} (ok : Strings.allowed p.reply = true)
    (source : rebase s x = s.value) (vis : Visible w j p.bag x) :
    Flow.Runs sys ((convert p s j x).bind next) w () t ↔
      Before p.bag s p.reply p.plan.kind p.plan.before ∧ Effects p.bag p.reply s ∧
      Flow.Runs sys (next (s.completion p.reply,s.trace)) w () t := by
  rw [Flow.Runs.bind_iff,convert]
  have got := TemporalWorld.lookup_iff (sys := sys) |>.mpr
    (And.intro (suppliedValue vis) (Eq.refl w))
  constructor
  · rintro ⟨_,_,act,tail⟩
    obtain ⟨_,first,body⟩ := seq_iff.mp act
    obtain ⟨pre,rfl⟩ := (before_iff (s := s) vis).mp first
    obtain ⟨_,_,read,coerce⟩ := Flow.Runs.bind_iff.mp body
    obtain ⟨rfl,rfl⟩ := TemporalWorld.deterministic got read
    obtain ⟨event,rfl,rfl⟩ := (perform_iff ok source).mp coerce
    exact ⟨pre,event,tail⟩
  · rintro ⟨pre,event,tail⟩
    exact ⟨_,_,seq_iff.mpr ⟨_,(before_iff vis).mpr ⟨pre,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,got,(perform_iff ok source).mpr ⟨event,rfl,rfl⟩⟩⟩,tail⟩

end JsProof.Test262.TemporalStringOptionComposition
