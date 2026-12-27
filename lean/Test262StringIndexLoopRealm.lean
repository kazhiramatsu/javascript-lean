import ObjectStringSeriesSearch
import ObjectStringSeriesUnits
import Test262StringCalls

/-! One String wrapper in a fresh projected realm. Lookups resolve the
static fromCharCode function and the inherited indexOf intrinsic. Each
indexOf invocation returns in the same heap after all three requests. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000

namespace JsProof.Test262.StringIndexLoop
open Objects
open Values (Text Number Datum)
open StringScripts (World getter)
open StringCalls (ops)

def staticKey := PrimitiveHome.key "fromCharCode"
def initial : World :=
  let h := StringCalls.initial
  {h with nodes := h.nodes ++ [{},{properties := [(staticKey,BoxedBrand.link 34)]}]}

def receiver := Objects.Value.object initial.nodes.length

def heap (s : Text) : World :=
  let (i,t) := initial.allocate (StringScripts.proto 13)
  {t with extra.wrappers := [(i,.primitive (.text s))]}

def Listed :=
  Properties.Method.mk ["String"] "fromCharCode" "fromCharCode" 1 ∈ Properties.standard "String" ∧
  Properties.Method.mk ["String","prototype"] "indexOf" "indexOf" 1 ∈
    Properties.standard "String"

theorem listed : Listed :=
  ⟨StringPosition.listed 0 rfl,StringPosition.listed 22 rfl⟩

def Installed (s : Text) :=
  Get getter (heap s) 35 staticKey (.object 35) 3 (.normal (.object 34),heap s) ∧
    StringCalls.Lookup (heap s) (.search .indexOf) receiver (heap s)

theorem installed (s : Text) : Installed s :=
  ⟨get_iff.mpr rfl,StringCalls.looked rfl⟩

def Created (s : Text) :=
  (StringCalls.Input.string true (StringCalls.Parser.datum (.text s))).eval initial =
    some (receiver,heap s) ∧ StringCalls.contents (heap s) receiver = some s

theorem literal (s : Text) (h : World) (good : Text.Representable s) :
    Strings.toText ops h (.primitive (.text s)) = some (.normal s,h) := by
  change (if Strings.allowed s then some (Objects.Completion.normal s)
    else none).map (fun c => (c,h)) = _
  rw [ite_eq_left (Strings.allowed_iff.mpr good)];rfl

theorem created (good : Text.Representable s) : Created s := by
  refine ⟨?_,rfl⟩
  change (Strings.toText ops initial (.primitive (.text s))).bind _ = _
  rw [literal s initial good];rfl

theorem boxed (good : Text.Representable s) :
    Strings.toText ops (heap s) receiver = some (.normal s,heap s) := by
  change (if Strings.allowed s then some (Objects.Completion.normal s)
    else none).map (fun c => (c,heap s)) = _
  rw [ite_eq_left (Strings.allowed_iff.mpr good)];rfl

def Invoked (s q : Text) (atPosition : Nat) (d : Datum) :=
  let y := Objects.Value.primitive (.text q)
  let n := Number.ofNat atPosition
  let p := Objects.Value.primitive (.number n)
  let events := [Strings.Event.text receiver (.normal s),.text y (.normal q),.number p (.normal n)]
  Strings.Executes ops (heap s) (Strings.Search.indexOf.plan receiver [y,p])
    ⟨.normal d,heap s,events⟩

theorem invoked (good : Text.Representable s) (valid : Text.Representable q) (p : Nat) :
    Invoked s q p (Strings.Search.answer s q (.ofNat p) .indexOf) := by
  apply Strings.run_iff.mp
  apply (Strings.Search.normal_iff .indexOf receiver _).mpr
  exact ⟨rfl,s,heap s,heap s,q,heap s,[],_,boxed good,⟨rfl,rfl⟩,
    literal q (heap s) valid,⟨Number.ofNat p,rfl,rfl,rfl⟩,rfl⟩

end JsProof.Test262.StringIndexLoop
