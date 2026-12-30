import Test262SymbolData
import Test262ShadowCall

/-!
Symbols cross the boundary unchanged. The current realm boxes a primitive
for prototype and constructor lookup. Any earlier agent state is allowed,
including an existing registry entry with the requested key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowSymbol
open JsProof.Values
open GlobalVisibility (ascii)
open Symbols (Pool Earlier next keyFor intern)
open SymbolPrototype (protoId wrapper wrapperId initial prototype withBox Member)
open PrimitiveHome (address key)

def created (h : Pool) (description : Text) :=
  Symbols.replay h [.create (some description)]

def Private (d : Text) := Symbols.Token.allocated (.localId 0 (some d))

def Crossed (id : Nat) :=
  ∀ w : ShadowCall.World Unit, ShadowCall.Transferred 0 0 w
    (ShadowCall.Val.symbol (C:=Unit) id) (.normal (.symbol id),w)

theorem crossed (id : Nat) : Crossed id := fun _ => .symbol

theorem receiver (i : Nat) (call : Objects.Calls SymbolPrototype.Slots) :
    Objects.Get call (withBox i) wrapperId (key "constructor")
      (.symbol i) 2 (.normal (.object (address .current .symbol)),withBox i) :=
  ⟨_,.parent (o:=wrapper) rfl rfl rfl (.own (o:=prototype)
    (d:=PrimitiveHome.link .current .symbol) rfl rfl),.data⟩

def text (d : Text) := Objects.Value.primitive (.text d)

structure Evidence (prior : Pool) (d k : Text) : Prop where
  fresh : (Private d).resolve (created prior d) = some (next prior)
  transferOrdinary : Crossed (next prior)
  localPrototype : Objects.Lineage.objectGet SymbolPrototype.realm initial (.symbol (next prior)) =
    some (.normal (.object protoId),withBox (next prior))
  localConstructor : ∀ call, Objects.Get call (withBox (next prior)) wrapperId (key "constructor")
    (.symbol (next prior)) 2 (.normal (.object (address .current .symbol)),withBox (next prior))
  distinctRealms : address .current .symbol ≠ address .foreign .symbol
  display : SymbolPrototype.call (created prior d) initial .toString (.symbol (next prior)) [] =
    .normal (text (SymbolPrototype.descriptive (some d)))
  transferRegistry : Crossed (intern k (created prior d)).1
  same : intern k (intern k (created prior d)).2 = intern k (created prior d)
  keyRecovered : keyFor (intern k (created prior d)).2 (intern k (created prior d)).1 = some k
  noKey : keyFor (intern k (created prior d)).2 (next prior) = none
  different : (intern k (created prior d)).1 ≠ next prior
  getter : prototype.own Member.description.key = some (.accessor (some Member.description.id) none false true)
  description : SymbolPrototype.call (intern k (created prior d)).2 initial .description
    (.symbol (next prior)) [] = .normal (text d)

theorem every_registry {prior : Pool} (valid : Earlier prior) (d k : Text) :
    Evidence prior d k := by
  have before : (Private d).resolve (created prior d) = some (next prior) :=
    (Symbols.creates_fresh valid [] (some d)).1
  have after : (Private d).resolve (intern k (created prior d)).2 = some (next prior) :=
    Symbols.stable (.registered k) (y:=.localId 0 (some d)) before
  have noKey : keyFor (intern k (created prior d)).2 (next prior) = none :=
    Symbols.resolved_key after
  have recovered := Symbols.key_recovers k (created prior d)
  have ne : (intern k (created prior d)).1 ≠ next prior := by
    intro eq
    rw [eq,noKey] at recovered;cases recovered
  refine ⟨before,crossed _,SymbolPrototype.lineage _,receiver _,PrimitiveHome.distinct _ _,
    ?_,crossed _,Symbols.intern_twice _ _,recovered,noKey,ne,SymbolPrototype.desc _,?_⟩
  · rw [SymbolPrototype.call_ok .direct,SymbolPrototype.response,Symbols.resolved_description before]
    rfl
  · rw [SymbolPrototype.call_ok .direct,SymbolPrototype.response,Symbols.resolved_description after]
    rfl

end JsProof.Test262.ShadowSymbol
