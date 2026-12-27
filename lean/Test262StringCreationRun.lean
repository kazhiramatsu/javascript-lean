import Test262StringCreationArgs

/-! Successful observations in legacy guards. A comparison against a
primitive string never invokes an object for strict equality. Loose
equality first uses ToPrimitive with no hint on a wrapper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCreation
open Objects
open StringScripts (World getter)
open PrimitiveHome (key)
open Values (Text Datum)

inductive Test where
  | typeOf (target : Text)
  | constructorIsString
  | prototypeInChain
  | compareText (strict equal : Bool) (target : Text)
  | same (target : Text)
  deriving Lean.ToExpr

def strictText (s : Text) : Objects.Value → Bool
  | .primitive d => Harness.strict d (.text s)
  | _ => false

def asPrimitive (h : World) (v : Objects.Value) :=
  Conversion.Exotic.run realm.ops.conversion realm.ops.toPrimitive h none v

def typeName (h : World) : Objects.Value → Option Text
  | .object i => do
    let .primitive (.text _) ← StringScripts.unbox h 14 i | none
    return Assignments.ascii "object"
  | .primitive (.text _) => some (Assignments.ascii "string")
  | _ => none

def observe (h : World) (v : Objects.Value) : Test → Option World
  | .typeOf s => do
    guard ((← typeName h v) = s)
    return h
  | .constructorIsString => do
    let .object i := v | none
    let (.normal fn,t) ← StringScripts.lookup h i (key "constructor") | none
    let (.normal target,u) ← StringScripts.lookup t 36 (key "String") | none
    guard (fn = target ∧ target = .object 35)
    return u
  | .prototypeInChain => do
    let .object i := v | none
    let (.normal (.object fn),t) ← StringScripts.lookup h 36 (key "String") | none
    let (.normal (.object j),u) ← StringScripts.lookup t fn (key "prototype") | none
    guard (← Lineage.contains u i j)
    return u
  | .compareText true yes s => do
    guard (strictText s v = yes)
    return h
  | .compareText false yes s => do
    let (.normal raw,t) ← asPrimitive h v | none
    guard (strictText s raw = yes)
    return t
  | .same s => do
    let .primitive d := v | none
    guard (Harness.same d (.text s))
    return h

theorem strict_distinct (h : World) (i : ObjectId) (s : Text) :
    observe h (.object i) (.compareText true false s) = some h := rfl

theorem loose_conversion (ok : observe h v (.compareText false yes s) = some t) :
    ∃ raw, Conversion.Exotic.Converts realm.ops.conversion realm.ops.toPrimitive h none v
      (.normal raw,t) ∧ strictText s raw = yes := by
  obtain ⟨⟨c,u⟩,converted,cont⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases cont
  | normal raw =>
    change (do guard (strictText s raw = yes);pure u) = some t at cont
    cases eq : strictText s raw with
    | true | false =>
      rw [eq] at cont
      cases yes <;> cases cont
      exact ⟨raw,Conversion.Exotic.run_iff.mp converted,eq⟩

theorem constructor_reads (ok : observe h (.object i) .constructorIsString = some t) :
    ∃ u, Get getter h i (key "constructor") (.object i) 3 (.normal (.object 35),u) ∧
      Get getter u 36 (key "String") (.object 36) 3 (.normal (.object 35),t) := by
  obtain ⟨⟨c,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal fn =>
    obtain ⟨⟨d,w⟩,second,done⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | typeError | throwValue => cases done
    | normal target =>
      dsimp only at done
      by_cases eq : fn = target ∧ target = .object 35
      · obtain ⟨rfl,rfl⟩ := eq
        cases done
        exact ⟨u,get_iff.mpr first,get_iff.mpr second⟩
      · simp only [guard,eq,ite_false] at done
        cases done

theorem inherited (ok : observe h (.object i) .prototypeInChain = some t) :
    ∃ fn u j, Get getter h 36 (key "String") (.object 36) 3 (.normal (.object fn),u) ∧
      Get getter u fn (key "prototype") (.object fn) 3 (.normal (.object j),t) ∧
      Lineage.isPrototypeOf boxes t (.object j) (.object i) = some (.normal true,t) ∧
      Reach t i j := by
  obtain ⟨⟨c,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal f =>
    cases f with
    | primitive | symbol => cases rest
    | object fn =>
      obtain ⟨⟨d,w⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      cases d with
      | typeError | throwValue => cases done
      | normal target =>
        cases target with
        | primitive | symbol => cases done
        | object j =>
          obtain ⟨b,hit,last⟩ := Assign.bind_some_iff.mp done
          cases b <;> cases last
          have chain := Lineage.object_test boxes hit
          exact ⟨fn,u,j,get_iff.mpr first,get_iff.mpr second,chain.1,chain.2.mp rfl⟩

theorem same_value (ok : observe h v (.same s) = some t) :
    v = .primitive (.text s) ∧ t = h := by
  cases v with
  | object | symbol => cases ok
  | primitive d =>
    cases eq : Harness.same d (.text s) with
    | true =>
      rw [observe,eq] at ok
      cases (Harness.same_iff ..).mp eq
      cases ok
      exact ⟨rfl,rfl⟩
    | false =>
      rw [observe,eq] at ok
      cases ok

end JsProof.Test262.StringCreation
