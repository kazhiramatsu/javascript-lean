import Test262AdditionPrimitiveOps

/-!
Ordering, exception identity, the default hint and argument projection. Primitive replies feed the shared calculation in source order. Object replies are never converted by a fallback method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

def reset (h : Store) := {h with extra := {h.extra with log := []}}

def testError (h : Store) (id : ObjectId) : Bool :=
  match Objects.get inactive h id (key "constructor") (.object id) 2 with
  | some (.normal (.object 8),_) => true
  | _ => false

def firstGetter := fail (note (initial .getter) (.access 4))

def secondGetter : Answer :=
  let s := note firstGetter.2 (.access 5)
  let t := {s with extra := {s.extra with count := 1}}
  fail (note (note (note t (.valueOf 5)) (.toString 5)) (.access 4))

theorem getter_order :
    Added (initial .getter) (.object 4) (.object 5) firstGetter ∧
    firstGetter.1 = .throwValue (.object 10) ∧ testError firstGetter.2 10 = true ∧
    firstGetter.2.extra.count = 0 ∧ firstGetter.2.extra.trace = [.access 4,.raised 10] ∧
    Added firstGetter.2 (.object 5) (.object 4) secondGetter ∧
    secondGetter.1 = .throwValue (.object 11) ∧ testError secondGetter.2 11 = true ∧
    secondGetter.2.extra.count = 1 ∧ secondGetter.2.extra.trace =
      [.access 4,.raised 10,.access 5,.valueOf 5,.toString 5,.access 4,.raised 11] :=
  ⟨addition.mp rfl,rfl,rfl,rfl,rfl,addition.mp rfl,rfl,rfl,rfl,rfl⟩

theorem ordinary_fallback :
    Objects.Compound.Converted arithmetic .add firstGetter.2 (.object 5)
      (.normal (str "[object Object]"),
        let s := note firstGetter.2 (.access 5)
        let t := {s with extra := {s.extra with count := 1}}
        note (note t (.valueOf 5)) (.toString 5)) :=
  Objects.Compound.convert_iff.mp rfl

def firstMethod :=
  let t := (readHook (initial .method) 4).2
  fail (note t (.own 4))

def secondMethod :=
  let s := (readHook (reset firstMethod.2) 5).2
  let t := note s (.own 5) (ascii "callCounter")
  let u := (readHook t 4).2
  fail (note u (.own 4))

theorem method_order :
    Added (initial .method) (.object 4) (.object 5) firstMethod ∧
    firstMethod.1 = .throwValue (.object 11) ∧ testError firstMethod.2 11 = true ∧
    firstMethod.2.extra.log = ascii "accessThrower" ∧
    firstMethod.2.extra.trace = [.access 4,.own 4,.raised 11] ∧
    Added (reset firstMethod.2) (.object 5) (.object 4) secondMethod ∧
    secondMethod.1 = .throwValue (.object 14) ∧ testError secondMethod.2 14 = true ∧
    secondMethod.2.extra.log = ascii "accessCountercallCounteraccessThrower" ∧
    secondMethod.2.extra.trace =
      [.access 4,.own 4,.raised 11,.access 5,.own 5,.access 4,.own 4,.raised 14] :=
  ⟨addition.mp rfl,rfl,rfl,rfl,rfl,addition.mp rfl,rfl,rfl,rfl,rfl⟩

def received :=
  let h := (inspect (initial .inspect) 4 [defaultHint]).2
  (inspect h 5 [defaultHint]).2

structure Argument (h : Store) (id : ObjectId) : Prop where
  length : Get inactive h id Assign.lengthKey (.object id) 1 (.normal (num 1),h)
  first : Get inactive h id (Assign.indexKey 0) (.object id) 1 (.normal defaultHint,h)
  absent : Get inactive h id (Assign.indexKey 1) (.object id) 2 (.normal .undef,h)

theorem inspected :
    Added (initial .inspect) (.object 4) (.object 5) (.normal (.primitive (.number .nan)),received) ∧
    received.extra.log = ascii "leftright" ∧ received.extra.trace = [.own 4,.own 5] ∧
    received.extra.left = some ⟨.object 4,10⟩ ∧ received.extra.right = some ⟨.object 5,11⟩ ∧
    Argument received 10 ∧ Argument received 11 :=
  ⟨addition.mp rfl,rfl,rfl,rfl,rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩⟩

def assign (h : Store) (value : V) := {h with extra := {h.extra with payload := value}}

def startWith (v : V) := assign (initial .outcome) v

theorem rejects_object (i : ObjectId) (d : Datum) :
    let h := startWith (.object i)
    let stopped := ((Objects.Completion.typeError : Result),note h (.own 4))
    Added h (.object 4) (.primitive d) stopped ∧
    Added h (.primitive d) (.object 4) stopped :=
  ⟨addition.mp rfl,addition.mp rfl⟩

theorem primitive_left (a b : Datum)
    (done : Compound.compute .add (.primitive a) (.primitive b) = some result) :
    let h := startWith (.primitive a)
    Added h (.object 4) (.primitive b) (result,note h (.own 4)) :=
  .done (Objects.Compound.convert_iff.mp rfl) (Objects.Compound.convert_iff.mp rfl) done

theorem primitive_right (a b : Datum)
    (done : Compound.compute .add (.primitive a) (.primitive b) = some result) :
    let h := startWith (.primitive b)
    Added h (.primitive a) (.object 4) (result,note h (.own 4)) :=
  .done (Objects.Compound.convert_iff.mp rfl) (Objects.Compound.convert_iff.mp rfl) done


theorem counted :
    Compound.compute .add (num 0) (num 1) = some (.normal (num 1)) ∧
    firstGetter.2.extra.count = 0 ∧ secondGetter.2.extra.count = 1 :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem symbol_errors :
    let h := startWith (.symbol primitive)
    let stopped : Answer := (.typeError,note h (.own 4))
    Added h (.object 4) (num 0) stopped ∧ Added h (num 0) (.object 4) stopped ∧
    Added h (.object 4) (str "") stopped ∧ Added h (str "") (.object 4) stopped :=
  ⟨addition.mp rfl,addition.mp rfl,addition.mp rfl,addition.mp rfl⟩

end JsProof.Test262.AdditionPrimitive
