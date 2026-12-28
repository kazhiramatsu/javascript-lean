import Test262RegExpTemplate
import ObjectRegExpQuery

/-! Extend the literal-replacement realm with both search entry points.
The String method invokes the resolved @@search on the actual literal.
The matcher and capture names have the same source as for replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAlternative
open Objects
open Values (Text)
open RegExpTemplate (Frame library text)
open StringScripts (State World proto)
open BoxedBrand (link)
open Strings.Protocol (Input getV)

def index := RegExpTemplate.initial.nodes.length
def symbolId := index + 1
def site : StringMethodLoan.Site := ⟨PrimitiveHome.key "search",index⟩

def initial : World :=
  let h := RegExpTemplate.initial
  let string := (h.node 13).getD {}
  let regexp := (h.node StringFlags.prototype).getD {}
  let k := Key.symbol Symbols.Constant.search.id
  let t := h.setNode 13 (string.put site.key (link index))
  let u := t.setNode StringFlags.prototype (regexp.put k (link symbolId))
  let fn := proto RegExpIterator.functionPrototype
  {u with nodes := u.nodes ++ [fn,fn]}

def dispatch (x : Frame) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject] => if fn = .object symbolId then
      Objects.RegExpQuery.run (library x).exec h receiver subject
    else none
  | _ => none

def protocol (x : Frame) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with
    strings.conversion.callable := fun h v =>
      decide (v = .object symbolId) || StringFlags.callable h v
    strings.conversion.call := dispatch x}

def query (x : Frame) (s : Text) : Input := ⟨.search,text s,.object x.id,.undef⟩

def search (x : Frame) (s : Text) :=
  Strings.Protocol.run .es2025 (protocol x) (query x s)

structure Searched (x : Frame) (s : Text) (h : World) (result : Objects.Value) (t : World) : Prop where
  string : Strings.Protocol.Executed .es2025 (protocol x) (query x s) h (.normal (some result),t)
  regexp : ∃ before v, getV (protocol x) before (query x s) =
      some (.normal (.object symbolId),v) ∧
    Objects.RegExpQuery.Executed (library x).exec v (.object x.id) (text s) (.normal result,t)

theorem searched (ok : search x s h = some (.normal (some value),t)) :
    Searched x s h value t := by
  have ran := Strings.Protocol.run_iff.mp ok
  obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
  refine ⟨ran,before,v,?_⟩
  change dispatch x v fn (.object x.id) [text s] = _ at hit
  rw [dispatch] at hit
  split at hit
  next same => subst fn;exact ⟨read,Objects.RegExpQuery.run_iff.mp hit⟩
  next => cases hit

end JsProof.Test262.RegExpAlternative

