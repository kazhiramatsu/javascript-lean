import Test262AsyncConstructRealmRead

/-!
A one-realm harness must observe every replacement. A two-realm
harness must execute the body on first next, update the creator's
global property and return a handled, fulfilled native promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct.Foreign
open GeneratorMeta (generatorBase generatorCtor generatorProto key poisonCall)

theorem constructor_properties :
    Objects.Get poisonCall fresh.heap generatorBase (key "constructor") (.object generatorBase)
      12 (.normal (.object generatorCtor),fresh.heap) ∧
    Objects.Get poisonCall fresh.heap bBase (key "constructor") (.object bBase)
      12 (.normal (.object bCtor),fresh.heap) ∧
    Objects.Get poisonCall fresh.heap bCtor (key "prototype") (.object bCtor)
      12 (.normal (.object bBase),fresh.heap) ∧
    fresh.data generatorBase (key "prototype") = some (.object generatorProto) :=
  ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl⟩

def checkedFor (count : Nat) (p : Script) : Bool :=
  decide (p.realms = count) && evaluate p

theorem checked_iff {p : Script} {count : Nat} :
    checkedFor count p = true ↔ p.realms = count ∧ p.Success := by
  rw [checkedFor,Bool.and_eq_true,decide_eq_true_eq,evaluate_iff]

def Pass (count : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parseSource ts = some p ∧
    p.realms = count ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Script} {count : Nat}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parseSource ts = some p)
    (ok : checkedFor count p = true) (strict : Bool) :
    Pass count strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,checked_iff.mp ok⟩

theorem Pass.replay {count : Nat} {strict : Bool} {effective : String}
    (h : Pass count strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parseSource ts = some p ∧
      checkedFor count p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,checked_iff.mpr ok⟩

theorem Pass.foreign {strict : Bool} {effective : String}
    (h : Pass 1 strict effective) :
    ∃ ts tests t, LexedWith lexAll strict effective ts ∧ parseSource ts = some (.loop tests) ∧
      tests ≠ [] ∧ Runs fresh tests t (tests.map wanted) ∧
      many fresh tests = some (t,tests.map wanted) ∧
      (tests.map wanted).length = tests.length := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  cases p with
  | effect => cases mode
  | loop tests =>
    obtain ⟨ne,t,steps⟩ := ok
    exact ⟨ts,tests,t,lex,read,ne,steps,many_iff.mpr steps,all_checks steps⟩

theorem Pass.creator {strict : Bool} {effective : String}
    (h : Pass 2 strict effective) :
    ∃ ts source expected e, LexedWith lexAll strict effective ts ∧
      parseSource ts = some (.effect source expected) ∧ run source = some e ∧
      Exact e expected ∧ prepare source = some e.ready ∧
      (∃ n, e.ready.active.code.work = .increment n ∧
        increment e.ready.paused globalA n = some e.heap) ∧
      e.tasks.lookup 0 = some (.settled (AsyncGeneratorRequests.ended.result 0)) ∧
      e.tasks.queue = [] ∧ e.tasks.unhandled = [] := by
  obtain ⟨ts,p,lex,read,mode,ok⟩ := h
  cases p with
  | loop => cases mode
  | effect source expected =>
    obtain ⟨e,run,post⟩ := ok
    exact ⟨ts,source,expected,e,lex,read,run,post,side_effect run post⟩

end JsProof.Test262.AsyncConstruct.Foreign
