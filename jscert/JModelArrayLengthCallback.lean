import JModelArrayLengthEffects
import FlowTypedSequencePush
import Test262ArraySizeOrder

/-!
A refusal after conversion is distinct from rejecting an initial lock.
Each conversion observes the selected method, the receiver and method
arguments. A user hook pushes the number hint and then locks length.
An ordinary hook counts, may lock and finally reads the live length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.LengthOrder
open Test262 Test262.ArraySizeOrder
open ArrayLengthVM
open Objects.Assign (lengthKey)
open GeneratorMeta (key unpack repack guarded)
open DataViewFlow (Trace)
variable {m : Method} {h t u z : Memory} {x y : Values.Number}

def Hook (m : Method) (h : Memory) (n : Values.Number) (t : Memory) :=
  trigger m h = some (n,t) ∧
  Read ArraySize.inert h source m.property (.object source) h.nodes.length
    (.normal (.object callback),h) ∧
  (conversion m).call h (.object callback) (.object source) (inputs m) =
    some (.normal (.primitive (.number n)),t) ∧
  Run (number (numbers m) (.object source)) h (.normal n,t)

theorem hook_iff : Hook m h x t ↔ trigger m h = some (x,t) := by
  refine ⟨fun ran => ran.1,?_⟩
  intro ran
  have hit := converted ran
  exact ⟨ran,read_iff.mpr hit.property,call_body hit.run,converted_iff.mpr hit.number⟩

def Lock (h t : Memory) :=
  Run (invoke (ArraySize.methods rangeProto) h.extra.receiver (.define .object (.object lockDesc))) h
    (.normal (.object h.extra.receiver),t)

theorem exotic {answer} (hit : Hook (.exotic answer) h x t) :
    x = answer ∧ (∀ c, Read c h h.extra.log (key "push") (.object h.extra.log) h.nodes.length
        (.normal (.object pushFn),h)) ∧
      ∃ mid, Trace (TypedSequencePlans.push h.extra.log
        [.primitive (.text (Assignments.ascii "number"))]) h () mid ∧ Lock mid t := by
  have ran := (converted hit.1).run
  obtain ⟨mid,added,tail⟩ := unpack ran
  obtain ⟨last,write,eq⟩ := unpack tail
  cases eq
  have pushed' := pushed added
  obtain ⟨_,_,body⟩ := unpack added
  exact ⟨rfl,fun c => read_iff.mpr (pushed'.1 c),mid,TypedSequencePlans.push_iff.mpr body,
    invoked_iff.mpr (locked write)⟩

theorem ordinary {delta test} (hit : Hook (.ordinary delta test) h x t) :
    ∃ next, Compound.ArithmeticNumber.sum h.extra.count delta = some next ∧
      ((next.strictEqual test = true ∧ t = bumped h next) ∨
       (next.strictEqual test = false ∧ Lock (bumped h next) t)) ∧
      ∀ c, Read c t t.extra.receiver lengthKey (.object t.extra.receiver) t.nodes.length
        (.normal (.primitive (.number x)),t) := by
  obtain ⟨next,sum,cases',seen⟩ := (converted hit.1).counter
  refine ⟨next,sum,?_,fun c => read_iff.mpr (seen c)⟩
  cases cases' with
  | inl hit => exact .inl hit
  | inr hit => exact .inr ⟨hit.1,invoked_iff.mpr hit.2⟩

def Attempted (m : Method) (h z : Memory) :=
  ∃ entered x t y u, beginCall m h = some entered ∧ Hook m entered x t ∧ Hook m t y u ∧
    Run (commit rangeProto h.extra.receiver m.fields x y) u (.normal false,z)

theorem attempted_iff : Attempted m h z ↔ attempt m h = some z := by
  constructor
  · rintro ⟨entry,x,t,y,u,beginCall',one,two,commit'⟩
    have done := run_iff.mp commit'
    rw [commit_effect] at done
    exact repack beginCall' (repack one.1 (repack two.1 (repack done rfl)))
  · intro ok
    obtain ⟨entered',ready,ok⟩ := unpack ok
    obtain ⟨⟨x,t⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨y,u⟩,second,ok⟩ := unpack ok
    obtain ⟨⟨status,w⟩,finish,ok⟩ := unpack ok
    cases status with
    | normal b =>
      cases b <;> cases ok
      exact ⟨_,_,_,_,_,ready,hook_iff.mpr first,hook_iff.mpr second,
        committed_iff.mpr (Objects.Arrays.SetLength.commit_iff.mp finish)⟩
    | _ => cases ok

theorem after_conversion (ok : Attempted m h z) :
    ∃ entered x t y u o n w final, beginCall m h = some entered ∧
      Hook m entered x t ∧ Hook m t y u ∧ Objects.Arrays.SetLength.compare x y = true ∧
      u.node h.extra.receiver = some o ∧ Objects.Arrays.lengthOf o = some (n,w) ∧
      Objects.Arrays.changeSize o n w m.fields (Objects.RegExpSplit.uint x) = (false,final) ∧
      z = u.setNode h.extra.receiver final := by
  obtain ⟨entry,x,t,y,u,ready,first,second,last⟩ := ok
  have finish := committed_iff.mp last
  generalize eq : (Objects.Completion.normal false,z) = out at finish
  cases finish with
  | rangeError => cases eq
  | @resized o n w same node size =>
    have refusal : (Objects.Arrays.changeSize o n w m.fields (Objects.RegExpSplit.uint x)).1 = false :=
      congrArg (fun status => match status with
        | Objects.Completion.normal b => b
        | _ => true) (congrArg Prod.fst eq.symm)
    refine ⟨_,_,_,_,_,_,_,_,_,ready,first,second,same,node,size,?_,congrArg Prod.snd eq⟩
    rw [← refusal]

theorem surfaces (ok : Attempted m h z) (first : Bool) :
    Run (invoke (methods m) h.extra.receiver (m.request first)) h (expected first,z) :=
  invoked_iff.mpr ((refused (attempted_iff.mp ok)).response first)

end JsProof.JSCert.Registered.LengthOrder
