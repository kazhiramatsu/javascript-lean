import Test262SmTypedPoisonRun
import Test262SmTypedPoisonFrom

/-!
Fresh Realm, unmodified typed intrinsics and successful host detach. The function initializer installs an ordinary callable, with its exact body retained in the environment. Its body creates proxies only on invocation, which the validation order excludes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoison
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry)
open TryCatch (World)


structure Closure where
  id : Nat
  code : Body

def Declared (l : Layout) (f : Closure) :=
  (l.store .detached).node f.id = some (.allocated .function) ∧
    (l.store .detached).callable (.object f.id) = true

theorem declared (l : Layout) (body : Body) : Declared l ⟨callbackId,body⟩ := ⟨rfl,rfl⟩

structure Done (b : Nat) (body : Body) (ps : List Probe) (t : World) (tr : List Event) : Prop where
  prepared : Setup b
  bound : Declared (layout b) ⟨callbackId,body⟩
  calls : Series (layout b) ps HarnessSelf.initial t tr

theorem Done.summary {b body ps t tr} (ok : Done b body ps t tr) :
    (expected b).length = some (b/4) ∧
    ((layout b).record .detached).outOfBounds = true ∧
    Event.enter body ∉ tr ∧
    t.nodes.length = HarnessSelf.initial.nodes.length + ps.length :=
  ⟨ok.prepared.size,TypedArrayStates.detached _,ok.calls.silent body,ok.calls.size⟩

def approved : Program → Bool
  | .fromTyped n => decide (n ≤ 4096)
  | .sequence b _ ps => complete b && ps.all safe

def Runs : Program → Prop
  | .fromTyped n => From n
  | .sequence b body ps => ∃ t tr, Done b body ps t tr

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | fromTyped n => rw [approved,decide_eq_true_eq,from_iff];exact Iff.rfl
  | sequence b body ps =>
    rw [approved,Bool.and_eq_true,setup_iff,series_iff (layout b) SmIntrinsicError.initial]
    constructor
    · rintro ⟨setup,t,tr,done⟩
      exact ⟨_,_,setup,declared _ body,done⟩
    · rintro ⟨t,tr,ok⟩
      exact ⟨ok.prepared,t,tr,ok.calls⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedPoison
