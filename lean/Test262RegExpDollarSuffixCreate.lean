import ObjectRegExpDollarRender
import ObjectRegExpInstantiate
import Test262RegExpLexicalMatchScope
import Test262RegExpReplaceCounter
import Test262RegExpCursorStore

/-! One let binding for new RegExp(). Both actuals are omitted.
The lexical binding is initialized after successful construction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open Objects.RegExpRecompile (Memory Runtime)
open RegExpInstantiate (Instantiated instantiated)
open TopLevel (Env)

structure Row where
  matched : Text
  position : Nat
  subject : Text
  expected : Text
  deriving Lean.ToExpr

structure Program where
  name : String
  steps : List Row
  deriving Lean.ToExpr

def start : Memory RegExpNames.Program State := ⟨RegExpTemplate.initial,fun _ => none⟩
def empty : RegExpNames.Program := ⟨.empty,[],false,false⟩

def factory : RegExpConstructor.Ops State :=
  {RegExpTemplate.factory with accepts := fun s f => s.isEmpty && f.isEmpty}

def runtime : Runtime RegExpNames.Program State where
  classify s f := if factory.accepts s f then some (.valid empty) else none
  coerce _ _ := none
  call := StringScripts.getter

def rx := start.heap.nodes.length
def initial := (start.heap.allocate StringFlags.literal).2
def slots := start.install rx ⟨[],[],empty⟩ initial
def frame : Frame := ⟨rx,[],[],empty⟩

theorem constructor :
    RegExpTemplate.globalRef.Read start.heap ∧
    factory.strings.isRegExp start.heap .undef = some (.normal false,start.heap) ∧
    Instantiated factory runtime start .undef .undef (.returned rx,slots) ∧
    slots.slots rx = some ⟨frame.source,frame.flags,frame.pattern⟩ ∧
    initial.node rx = some StringFlags.literal ∧ start.heap.node rx = none :=
  ⟨Lookup.read rfl,rfl,instantiated rfl,Objects.RegExpRecompile.here _ _ _ _,
    start.heap.node_allocate _,start.heap.allocate_fresh StringFlags.literal⟩

def base : Env := ⟨(start.heap.node globalId).getD {},[]⟩
def uninitialized (name : String) := base.push (key name) ⟨none,true⟩
def localEnv (name : String) := (uninitialized name).push (key name) ⟨some (.object rx),true⟩

theorem binding (name : String) (strict : Bool) :
    base.declare (.script strict) (key name) .mutable = some (uninitialized name) ∧
    RegExpLexicalMatch.Initialized strict (uninitialized name) name (.object rx) (localEnv name) :=
  ⟨rfl,RegExpLexicalMatch.stored strict (TopLevel.initialize_head base _ _ _)⟩

end JsProof.Test262.RegExpDollarSuffix
