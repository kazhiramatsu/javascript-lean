import Test262IteratorCounterFold

/-!
Each source binds the order of callback effects, the checks made
during the traversal and the final value and length observations.
The callback is an arrow function with no outer this access.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)

def Program.run : Program → Option Memory
  | .filter test => IteratorCounter.filter test
  | .effects g xs => IteratorCounter.effects g xs
  | .reduce xs n => IteratorCounter.reduce xs n

def Complete (z : Memory) : Program → Prop
  | .filter test =>
    ∃ a i h r t u j, create test = some (a,i,h) ∧ start a i h = some (r,t) ∧
      visit a r 24 t = some u ∧ Visited a r t u ∧
      localValue u "resultCount" = some (.primitive test.observed) ∧
      IteratorBox.Driver.ask a u i .next = some (.normal (.object j),z) ∧
      staticRead z j valueKey = some (.primitive test.value) ∧
      staticRead z j doneKey = some (.primitive test.done)
  | .effects g xs =>
    ∃ log h i t fn u a r b,
      IteratorFrom.initial.allocate IteratorStream.fresh = (log,h) ∧
      IteratorStream.instantiate h g = some (.object i,t) ∧ t.allocate func = (fn,u) ∧
      a = mapActions fn (push log) ∧ prepare a .forEach u i fn = some (r,b) ∧
      consume a r b (.forEach fn) = some (.undef,z) ∧
      IteratorStream.readArray z log = some (xs.map Value.primitive)
  | .reduce xs n =>
    ∃ a i seed h v len, load xs n = some (a,i,seed,h) ∧ fold a i seed h = some (v,z) ∧
      verify a v z = some z ∧
      staticRead z a Assign.lengthKey = some (.primitive (.number len)) ∧
      before z a len = some v ∧ localValue z "assertionCount" = some (.primitive (.number len))

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | filter test =>
    constructor
    · intro ok
      obtain ⟨⟨a,i,h⟩,made,rest⟩ := unpack ok
      obtain ⟨⟨r,t⟩,begun,rest⟩ := unpack rest
      obtain ⟨u,walk,rest⟩ := unpack rest
      obtain ⟨_,count,rest⟩ := unpack rest
      obtain ⟨⟨exit,s⟩,ran,rest⟩ := unpack rest
      cases exit with
      | normal v =>
        cases v with
        | object j =>
          obtain ⟨_,value,rest⟩ := unpack rest
          obtain ⟨_,done,eq⟩ := unpack rest
          cases eq
          exact ⟨_,_,_,_,_,_,_,made,begun,walk,visited walk,of_decide_eq_true (guarded count),
            ran,of_decide_eq_true (guarded value),of_decide_eq_true (guarded done)⟩
        | _ => cases rest
      | _ => cases rest
    · rintro ⟨_,_,_,_,_,_,_,made,begun,walk,_,count,ran,value,done⟩
      refine repack made (repack begun (repack walk ?_))
      rw [decide_eq_true count]
      refine repack (show (guard true : Option Unit) = some () from rfl) (repack ran ?_)
      dsimp only
      rw [decide_eq_true value,decide_eq_true done]
      rfl
  | effects g xs =>
    constructor
    · exact logged
    rintro ⟨_,_,_,_,_,_,_,_,_,init,made,alloc,rfl,begun,ran,checked⟩
    cases init
    cases alloc
    refine repack made (repack begun (repack ran ?_))
    dsimp only [Value.undef]
    rw [decide_eq_true checked]
    rfl
  | reduce xs n =>
    constructor
    · intro ok
      obtain ⟨⟨a,i,seed,h⟩,init,rest⟩ := unpack ok
      obtain ⟨⟨v,t⟩,ran,check⟩ := unpack rest
      obtain ⟨eq,len,size,read,count⟩ := verified check
      cases eq
      exact ⟨_,_,_,_,_,_,init,ran,check,size,read,count⟩
    · rintro ⟨_,_,_,_,_,_,init,ran,check,_⟩
      exact repack init (repack ran check)

theorem Complete.unique {w} (one : Complete z p) (two : Complete w p) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨helper,t,run_iff.mp ran⟩
  · rintro ⟨helper,t,done⟩
    exact ⟨helper,by rw [run_iff.mpr done];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.IteratorCounter
