import Test262BinaryEval
import Test262ThrowValueLaws
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §§13.11, 14.14 and 14.15. The returned completion of x() bypasses the right expression and every following diagnostic. The direct caller supplies undefined as thisArgument. These functions never read this, so the non-strict receiver substitution has no observable effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityThrow
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open BinaryScript (World evaluate initial)
open AnnexProperty (allowed permit)

open BinaryScript (done fail put generate findBody execute forward callFree record)

def body (v : V) : BinaryScript.Closure := ⟨true,.value v,none,none⟩

def declare (h : World) (name : String) (v : V) :=
  let (fn,t) := generate h (body v)
  put t name fn

def setup (x y : V) := declare (declare initial "x" x) "y" y
def first := initial.nodes.length
def second := first + 2

theorem installed (x y : V) :
    BinaryScript.lookup (setup x y) "x" = some (.object first) ∧
    BinaryScript.lookup (setup x y) "y" = some (.object second) ∧
    first ≠ second ∧
    findBody (setup x y) first = some (body x) ∧
    findBody (setup x y) second = some (body y) :=
  ⟨rfl,rfl,by decide,rfl,rfl⟩

theorem called {id : Objects.ObjectId} (strict : Bool) (found : BinaryScript.lookup h name = some (.object id))
    (code : findBody h id = some (body v)) :
    evaluate strict (.call name) h =
      some (.error (.thrown v),record h id .undef []) := by
  rw [evaluate,BinaryScript.reference,found]
  change callFree strict (.object id) h = _
  rw [callFree]
  rw [code]
  cases strict <;> exact congrArg (fun x => BinaryScript.lift x)
    (BinaryScript.user_throw (v := v) (r := .undef) (args := []) code)

theorem stop_left (negative : Bool) (right : BinaryScript.Expr)
    (hit : evaluate strict left h = some (.error e,t)) :
    evaluate strict (.binary (.equal true negative) left right) h = some (.error e,t) := by
  rw [evaluate,BinaryScript.binary,hit]; rfl

theorem stop_right (negative : Bool) (a : evaluate strict left h = some (.ok value,t))
    (b : evaluate strict right t = some (.error e,u)) :
    evaluate strict (.binary (.equal true negative) left right) h = some (.error e,u) := by
  rw [evaluate,BinaryScript.binary,a]
  change forward (evaluate strict right t) _ = _
  rw [b]; rfl

def pair (negative : Bool) : BinaryScript.Expr :=
  .binary (.equal true negative) (.call "x") (.call "y")

theorem left_only (strict negative : Bool) (x y : V) :
    evaluate strict (pair negative) (setup x y) =
      some (.error (.thrown x),record (setup x y) first .undef []) :=
  stop_left negative _ (called strict (installed x y).1 (installed x y).2.2.2.1)

theorem trace (strict negative : Bool) (x y : V)
    (ok : evaluate strict (pair negative) (setup x y) = some (fault,t)) :
    fault = .error (.thrown x) ∧ t.extra.calls = [⟨first,.undef,[]⟩] ∧
      BinaryScript.lookup t "x" = some (.object first) ∧ BinaryScript.lookup t "y" = some (.object second) ∧
      BinaryScript.lookup t "e" = none := by
  rw [left_only] at ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

inductive Source where
  | literal (value : V)
  | calls (negative : Bool)
  deriving Lean.ToExpr

def action (mode : Bool) : Source → TryFlow.Action World V
  | .literal v => TryFlow.raise v
  | .calls negative => fun h => do
    let (.error (.thrown v),t) ← evaluate mode (pair negative) h | none
    pure (.thrown v,t)

theorem pair_threw (strict negative : Bool) (x y : V) :
    action strict (.calls negative) (setup x y) =
      some (.thrown x,record (setup x y) first .undef []) :=
  repack (left_only strict negative x y) rfl

theorem no_normal (ok : action mode source h = some (exit,t)) :
    ∃ value, exit = .thrown value := by
  cases source with
  | literal => cases ok; exact ⟨_,rfl⟩
  | calls =>
    obtain ⟨_,_,done⟩ := unpack ok
    split at done
    next => cases done; exact ⟨_,rfl⟩
    next => cases done

end JsProof.Test262.EqualityThrow
