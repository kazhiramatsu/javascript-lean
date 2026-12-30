import Test262StringBoundGlobalEval

/-! The target receives the saved global, not the receiver of the
subsequent Call. Convert through its actual toString method, compile
the primitive argument as a fresh RegExp and execute @@match. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundMatch
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitTagged (ops library)
open StringPattern (compile create invoke Compiled Created Invoked)
def text (s : Text) := Objects.Value.primitive (.text s)
def request (r : Objects.Value) (p : Text) : Strings.Protocol.Input :=
  ⟨.matching,r,text p,.undef⟩

def target (h : World) (r : Objects.Value) (p : Text) :
    Option (Outcome State Objects.Value) := do
  let (.normal none,t) ← Strings.Protocol.run .es2025 (library []) (request r p) h | none
  let (.normal s,u) ← Strings.toText (ops []) t r | none
  let (.normal body,w) ← StringPattern.source u (.text p) | none
  let (re,fresh) := create (← compile body) w
  invoke .matching re fresh (text s)

def Called (h : World) (r : Objects.Value) (p : Text) (out : Outcome State Objects.Value) :=
  ∃ t s u body w pat re fresh,
    Strings.Protocol.Executed .es2025 (library []) (request r p) h (.normal none,t) ∧
    Strings.Coerced (ops []) t r .string (ops []).codec.asText (.normal s,u) ∧
    StringPattern.Source u (.text p) body w ∧ Compiled body pat ∧ Created pat w re fresh ∧
    Invoked .matching re fresh (text s) out

theorem called (ok : target h r p = some out) : Called h r p out := by
  obtain ⟨gate,dispatch,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next t =>
    obtain ⟨answer,receiver,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next s u =>
      obtain ⟨res,source,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next body w =>
        obtain ⟨pat,grammar,ran⟩ := Assign.bind_some_iff.mp rest
        exact ⟨t,s,u,body,w,pat,_,_,Strings.Protocol.run_iff.mp dispatch,
          Strings.coerce_iff.mp receiver,StringPattern.sourced source,
          StringPattern.compiled grammar,StringPattern.created pat w,StringPattern.invoked ran⟩
      next => cases rest
    next => cases rest
  next => cases rest

def dispatch : BoundForward.Call State := fun h f r args => do
  guard (f = Method.matching.target)
  let [.primitive (.text p)] := args | none
  target h r p

def run (h : World) (p : Text) := (frame .matching).invoke dispatch h .undef [text p]

theorem run_ok (ok : run h p = some out) :
    Called h global p out ∧ ∀ thisValue,
      (frame .matching).invoke dispatch h thisValue [text p] = some out := by
  have hit : target h global p = some out := ok
  exact ⟨called hit,fun _ => ok⟩

end JsProof.Test262.StringBoundMatch
