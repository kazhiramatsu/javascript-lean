import ObjectRegExpStrictReset
import Test262RegExpTemplateFactory
import Test262RegExpTemplateCall
import Test262RegExpRecompileWrite

/-! Both methods are reached through the primitive String receiver.
The well-known symbol lookup then runs on the actual fresh RegExp.
Repeated calls retain the heap and create distinct literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpStrictReset
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open Objects.RegExpReset (Readable Barrier)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringScripts (proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpRecompile (lockWith LockedWith lockedWith)

def matchId := RegExpTemplate.initial.nodes.length
def defineId := matchId + 1
def objectId := matchId + 2
def errorId := matchId + 3

def initial : World :=
  let h := RegExpTemplate.initial
  let fn := proto functionPrototype
  let s := ((h.node 13).getD {}).put (key "match") (BoxedBrand.link matchId)
  let o := proto functionPrototype [(key "defineProperty",BoxedBrand.link defineId)]
  let g := (((h.node globalId).getD {}).put (key "Object") (BoxedBrand.link objectId)).put
    (key "TypeError") (BoxedBrand.link errorId)
  let t := ((h.setNode 13 s).setNode globalId g).setNode StringFlags.matcher fn
  {t with nodes := t.nodes ++ [fn,fn,o,fn]}

def paths : List Lookup :=
  [⟨globalId,key "Object",.object objectId⟩,⟨objectId,key "defineProperty",.object defineId⟩]

def kind : Lookup := ⟨globalId,key "TypeError",.object errorId⟩

def fields (n : Option Nat) : RegExpMatch.Fields :=
  (key "writable",.datum (.flag false)) ::
  match n with
  | none => []
  | some v => [(key "value",.datum (number v))]

def define (h : World) (i : ObjectId) (n : Option Nat) : Option World := do
  if resolve h paths then
    let m ← lockWith ⟨h,fun _ => none⟩ i (fields n)
    return m.heap
  else none

def Defined (h : World) (i : ObjectId) (n : Option Nat) (t : World) :=
  Resolved h paths ∧ ∃ m, LockedWith ⟨h,fun _ => none⟩ i (fields n) m ∧ m.heap = t

theorem defined (ok : define h i n = some t) : Defined h i n t := by
  unfold define at ok
  split at ok
  next yes =>
    obtain ⟨m,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨resolved yes,m,lockedWith hit,rfl⟩
  next => cases ok

inductive Method where
  | matching | replace (template : Text)
  deriving Lean.ToExpr

def Method.site : Method → StringMethodLoan.Site
  | .matching => ⟨key "match",matchId⟩
  | .replace _ => RegExpTemplate.site false

def Method.hook : Method → ObjectId
  | .matching => StringFlags.matcher
  | .replace _ => StringFlags.replace

def Method.request (s : Text) (i : ObjectId) : Method → Strings.Protocol.Input
  | .matching => ⟨.matching,text s,.object i,.undef⟩
  | .replace r => ⟨.replace,text s,.object i,text r⟩

def Method.valid : Method → Bool
  | .matching => true
  | .replace r => Strings.allowed r

def dispatch (x : Frame) (h : World) (f receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [arg] => if f = .object StringFlags.matcher then
      Objects.RegExpMatches.run (library x) h receiver arg else none
  | args => RegExpTemplate.dispatch x h f receiver args

def protocol (x : Frame) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x}

end JsProof.Test262.RegExpStrictReset
