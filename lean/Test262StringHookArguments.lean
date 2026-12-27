import Test262ArgumentsState
import Test262StringEditionRealm

/-! §§10.4.4.6–7. A hook with an empty simple parameter list has
no parameter aliases in either mode. The observable projection is
the same arguments object used by the descriptor model, with neither
callee nor @@iterator read. Every observed property is own data. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
open Objects
open StringScripts (State World getter)
open Values (Text)

def text (s : Text) := Objects.Value.primitive (.text s)

def object (vs : List Objects.Value) := Arguments.visible 0 vs

def links (strict : Bool) (vs : List Objects.Value) :=
  if strict then [] else ArgumentScripts.aliases 0 [] vs

theorem no_alias (strict : Bool) (vs : List Objects.Value) : links strict vs = [] := by
  cases strict <;> rfl

theorem length {h : World} (hit : h.node i = some (object vs)) :
    Get getter h i Assign.lengthKey (.object i) 3
      (.normal (.primitive (.number (.ofNat vs.length))),h) :=
  ⟨some ⟨i,Arguments.size vs.length⟩,.own hit (Arguments.initial_length ..),.data⟩

theorem index {h : World} (hit : h.node i = some (object vs))
    (small : vs.length ≤ Arrays.maxLength) (idx : n < Arrays.maxLength)
    (arg : Arguments.atIndex vs n = some v) :
    Get getter h i (Assign.indexKey n) (.object i) 3 (.normal v,h) := by
  have desc := Arguments.initial_index 0 vs n small idx
  rw [arg] at desc
  exact ⟨some ⟨i,Descriptor.fresh v⟩,.own hit desc,.data⟩

def save (h : World) (this : Objects.Value) (vs : List Objects.Value) : World :=
  let (i,t) := h.allocate (object vs)
  {t with extra := {t.extra with
    locals := ⟨"this",this,false⟩ :: ⟨"args",.object i,false⟩ :: t.extra.locals
    ticks := "call" :: t.extra.ticks}}

def Captured (h : World) (this : Objects.Value) (vs : List Objects.Value) (t : World) :=
  (∀ strict, links strict vs = []) ∧
    t.extra.count "call" = h.extra.count "call" + 1 ∧
    t.extra.read "this" = some this ∧
    ∃ i, h.node i = none ∧ t.node i = some (object vs) ∧
      t.extra.read "args" = some (.object i) ∧
      Get getter t i Assign.lengthKey (.object i) 3
        (.normal (.primitive (.number (.ofNat vs.length))),t) ∧
      ∀ n v, Arguments.atIndex vs n = some v →
        Get getter t i (Assign.indexKey n) (.object i) 3 (.normal v,t)

theorem bounded (arg : Arguments.atIndex vs n = some v) : n < vs.length := by
  induction vs generalizing n with
  | nil => cases arg
  | cons x xs ih =>
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.succ_lt_succ (ih arg)

theorem captured (h : World) (this : Objects.Value) {vs : List Objects.Value}
    (small : vs.length ≤ Arrays.maxLength) : Captured h this vs (save h this vs) := by
  let i := h.nodes.length
  have hit : (save h this vs).node i = some (object vs) := h.node_allocate (object vs)
  refine ⟨fun strict => no_alias strict vs,rfl,rfl,i,h.allocate_fresh (object vs),hit,rfl,
    length hit,?_⟩
  intro n v arg
  exact index hit small (Nat.lt_of_lt_of_le (bounded arg) small) arg

end JsProof.Test262.StringHook
