import Test262SmMethodLiteralTrace
import ObjectCompoundEnv
import Test262RealmNames

/-!
The duplicate-property test demands a non-callable primitive. The method name property supplies no lexical binding. Unbound identifier evaluation creates a fresh reference error in the shared harness projection, where constructor identity is checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open Objects.Compound.Env (Context Record)
open TryCatch (World)
open SmIntrinsicError (Ready Checked next)

/-- Names in the method body, the assert.throws callback and the global
Script. The standard realm and test harness do not define method. -/
def scopeNames : Nat → List String
  | 0 | 1 => ["arguments"]
  | _ => ["syntaxError","b","c","i","a","unique_sym","registered_sym",
      "code","obj","obj2","testStrictMode"] ++ Realm.names

def scope := [Record.frame 0,.frame 1,.frame 2]

def env (strict : Bool) : Context TryCatch.State where
  name := ascii "method"
  strict := strict
  unscopables := 0
  calls := TryCatch.calls
  load _ i := if (scopeNames i).contains "method" then some .undef else none
  store _ _ _ := none
  referenceError h := (.object h.nodes.length,next .reference h)

structure Absent (strict : Bool) (h t : World) : Prop where
  lookup : Objects.Compound.Env.Resolves (env strict) h scope (.normal none,h)
  thrown : Objects.Compound.Env.read (env strict) h none =
    some (.throwValue (.object h.nodes.length),t)
  checked : Checked .reference h t

theorem absent (strict : Bool) {h} (ready : Ready h) :
    Absent strict h (next .reference h) :=
  ⟨.next rfl (.next rfl (.next rfl .absent)),rfl,ready.checked _⟩

/-- Reject an unsupported dispatch. The TypeError case in this language
must have read a primitive in the last duplicate property. -/
def wrong (s : State) : Bool :=
  match Objects.get (hooks s) s.heap home (key "meth") (.object home) 4 with
  | some (.normal (.primitive _),_) => true
  | _ => false

def Wrong (s : State) :=
  ∃ v t, Get (hooks s) s.heap home (key "meth") (.object home) 4
    (.normal (.primitive v),t) ∧ Invocation.Invoked (ops s) s.heap (.object home)
      (key "meth") [] (.typeError,t)

theorem wrong_iff {s} : wrong s = true ↔ Wrong s := by
  constructor
  · unfold wrong
    intro ok
    split at ok <;> try contradiction
    rename_i seen
    exact ⟨_,_,get_iff.mpr seen,
      .method (.property rfl seen) (.invalid (fun _ bad => by cases bad))⟩
  · rintro ⟨_,_,seen,_⟩
    rw [wrong,get_iff.mp seen]

def missing (s : State) : Bool :=
  match Indexed.read s.heap home (key "method") with
  | some (.object i) =>
    match lookup i s.closures with
    | some .unbound => true
    | _ => false
  | _ => false

def Missing (s : State) :=
  ∃ i, Indexed.read s.heap home (key "method") = some (.object i) ∧
    lookup i s.closures = some .unbound ∧ (ops s).callable s.heap i = true

theorem missing_iff {s} : missing s = true ↔ Missing s := by
  constructor
  · unfold missing
    intro ok
    split at ok <;> try contradiction
    rename_i seen
    split at ok <;> try contradiction
    rename_i code
    exact ⟨_,seen,code,congrArg Option.isSome code⟩
  · rintro ⟨_,seen,code,_⟩
    rw [missing,seen]
    exact (show (match lookup _ _ with | some .unbound => true | _ => false) = true by
      rw [code])

def checkFault (x : Slice) (test : State → Bool) :=
  ((execute start x).map test).getD false

theorem fault_iff {xs test} {post : State → Prop}
    (valid : ∀ {s}, test s = true ↔ post s) :
    checkFault xs test = true ↔ ∃ t, Steps start xs t ∧ post t := by
  constructor
  · intro ok
    unfold checkFault at ok
    cases seen : execute start xs with
    | none => rw [seen] at ok;cases ok
    | some t =>
      rw [seen] at ok
      exact ⟨_,execute_iff.mp seen,valid.mp ok⟩
  · rintro ⟨_,seen,validPost⟩
    rw [checkFault,execute_iff.mpr seen]
    exact valid.mpr validPost

end JsProof.Test262.SmMethodLiteral
