import Test262TemporalDurationStringInvoke

/-!
Accepted statements cannot redeclare a lexical binding. A query reads
its input from the saved environment, resolves the method in the input
realm, and observes the exact value produced by that call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

structure Answer (strict helper : Bool) (r : Realm) (s : Site) (e : Env) (q : Query)
    (w t : World S) : Prop where
  harness : q.expected.helper = helper
  op : q.call.op = s.op
  resolution : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  callable : r.calls r.fn = true
  ran : ∃ d result v, DurationLiteral.Parsed q.arg.value d ∧ d.valid = true ∧
    Invocation r s e q.arg d w q.call result v t ∧ Observed r s t result v q.expected

variable {helper seen : Bool}

theorem answer (strict : Bool) {test : Query}
    (ambient : Ambient r s w) (locals : Locals r w e) (ok : allowed helper s e test = true) :
    ∃ t, Answer strict helper r s e test w t ∧ w.extendsHeap t := by
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨kind,op⟩,yes⟩ := ok
  cases parsed : DurationLiteral.parse test.arg.value with
  | none => rw [parsed] at yes; cases yes
  | some d =>
    rw [parsed] at yes
    change (d.valid && (eval e s d test.call).any (fun v => agree v test.expected)) = true at yes
    obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp yes
    cases ev : eval e s d test.call with
    | none => rw [ev] at checked; cases checked
    | some y =>
      rw [ev] at checked
      have h := DurationLiteral.parsed parsed
      obtain ⟨v,t,invoked,out,ext⟩ := invoke ambient locals op h valid ev
      exact ⟨_,⟨kind,op,ambient.live.resolved strict,ambient.live.callable,
        d,y,v,h,valid,invoked,observed (ambient.keep ext) out checked⟩,ext⟩

inductive Runs (strict helper : Bool) (r : Realm) (s : Site) :
    Bool → Env → World S → List Statement → World S → Prop where
  | done {en z} : Runs strict helper r s true en z [] z
  | bind {flag en n input y a b c id rest} :
      fresh en n = true → input.family = s.family →
      input.evaluate = some y → input.Valid y → Make r a y id b →
      Runs strict helper r s flag ((n,some y)::en) b rest c →
      Runs strict helper r s flag en a (.bind n input::rest) c
  | observe {flag en a b c query rest after} :
      Answer strict helper r s en query a b → reserve en query.result = some after →
      Runs strict helper r s true after b rest c →
      Runs strict helper r s flag en a (.observe query::rest) c

theorem runs (strict : Bool) {steps} (ambient : Ambient r s w) (locals : Locals r w e)
    (ok : checkSteps helper s seen e steps = true) :
    ∃ t, Runs strict helper r s seen e w steps t ∧ w.extendsHeap t := by
  induction steps generalizing seen e w with
  | nil =>
    rw [checkSteps] at ok
    cases ok
    exact ⟨_,.done,World.unchanged _⟩
  | cons st rest ih =>
    cases st with
    | bind n input =>
      rw [checkSteps,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨newName,family⟩,checked⟩ := ok
      cases ev : input.evaluate with
      | none => rw [ev] at checked; cases checked
      | some y =>
        rw [ev] at checked
        have valid := TemporalConstruct.valid ev
        obtain ⟨j,u,made,slot,ext⟩ := allocate r w valid.2.2.2
        obtain ⟨t,tail,more⟩ := ih (seen := seen) (ambient.keep ext)
          ((locals.keep ext).bind n slot) checked
        exact ⟨_,.bind newName family ev valid made tail,World.append ext more⟩
    | observe query =>
      rw [checkSteps,Bool.and_eq_true] at ok
      obtain ⟨good,checked⟩ := ok
      cases save : reserve e query.result with
      | none => rw [save] at checked; cases checked
      | some next =>
        rw [save] at checked
        obtain ⟨u,call,ext⟩ := answer strict ambient locals good
        obtain ⟨t,tail,more⟩ := ih (seen := true) (ambient.keep ext)
          ((locals.keep ext).reserve_result save) checked
        exact ⟨_,.observe call save tail,World.append ext more⟩

end JsProof.Test262.TemporalDurationString
