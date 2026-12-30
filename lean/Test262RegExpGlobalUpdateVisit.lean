import Test262RegExpGlobalUpdateSite
import ObjectArrayDenseForEach

/-! Resolve Array.prototype.forEach on the returned array, allocate
a fresh closure, and visit the actual result. The event trace fixes
every callback value, index, receiver, and undefined thisArgument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpGlobalUpdate
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpStrictReset (Method protocol dispatch)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open StringScripts (getter proto)
open RegExpMatch (Lookup)
open ArrayCallback (Trail Executes)
open ArrayCallback.Dense (request ops events)

def eachId := RegExpStrictReset.initial.nodes.length
def fn := proto RegExpIterator.functionPrototype
def key := PrimitiveHome.key "forEach"
def initial : World :=
  let h := RegExpStrictReset.initial
  let arr := ((h.node 1).getD {}).put key (BoxedBrand.link eachId)
  (h.setNode 1 arr).allocate fn |>.2

def each (i : ObjectId) : Lookup := ⟨i,key,.object eachId⟩

def predicate (want : Text) : Objects.Value → Bool
  | .primitive d => Harness.same d (.text want)
  | _ => false

def expected (i f n : Nat) (want : Text) :=
  events i f 0 (List.replicate n (text want))

def visit (i n : Nat) (want : Text) (h : World) : Option World := do
  if (each i).check h then
    let (f,u) := h.allocate fn
    let row ← ArrayCallback.run (ops getter f (predicate want)) u (request i f) n
    if row.result = .normal .undef ∧ row.events = expected i f n want then
      some row.heap
    else none
  else none

structure Visited (i n : Nat) (want : Text) (h t : World) : Prop where
  lookup : (each i).Read h
  calls : ∃ f u, h.allocate fn = (f,u) ∧ h.node f = none ∧
    Executes (ops getter f (predicate want)) u (request i f)
      ⟨.normal .undef,t,expected i f n want⟩

theorem visited (ok : visit i n want h = some t) : Visited i n want h t := by
  unfold visit at ok
  split at ok
  next present =>
    obtain ⟨⟨result,u,ev⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next yes =>
      dsimp only at yes
      obtain ⟨rfl,rfl⟩ := yes
      cases done
      exact ⟨Lookup.read present,_,_,rfl,h.allocate_fresh fn,
        (ArrayCallback.run_iff.mp ran).1⟩
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpGlobalUpdate
