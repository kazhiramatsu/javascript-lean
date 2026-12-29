import ObjectTemporalNumberObserver
import Test262CompoundNumbers

/-!
A shared object literal with a data method valueOf. The method closes
over a mutable counter, uses Number addition for the postfix update
and returns a primitive. A missing @@toPrimitive is justified by
ordinary lookup on both the literal and its prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberCounter
open Objects Objects.Temporal Objects.Conversion
open Values (Number)
open Compound.ArithmeticNumber (sum)

structure State where
  binding : Number
  entries : Nat
  deriving DecidableEq

def initial : State := ⟨.posZero,0⟩
def once : State := ⟨.ofNat 1,1⟩

def increment (s : State) : Option State := do
  return ⟨← sum s.binding (.ofNat 1),s.entries + 1⟩

theorem increment_initial : increment initial = some once := by decide +kernel

structure Method where
  proto : ObjectId
  symbol : SymbolId
  fn : ObjectId
  owner : ObjectId
  result : Number

def literal (q : Method) : Object where
  prototype := some q.proto
  properties := [(valueOfKey,.fresh (.object q.fn))]

def tracked (w : World S) (s : State) : Heap State := ⟨w.heap.nodes,s⟩
def rejectGetter : Calls State := fun _ _ _ h => (.typeError,h)

def ops (q : Method) : Operations State where
  get h i k := Objects.get rejectGetter h i k (.object i) 2
  callable _ v := decide (v = .object q.fn)
  call h f receiver args :=
    if f = .object q.fn ∧ receiver = .object q.owner ∧ args = [] then
      match increment h.extra with
      | none => none
      | some next => some (.normal (.primitive (.number q.result)),{h with extra := next})
    else none

variable {S : Type} {q : Method} {w t : World S} {sym : SymbolId} {proto : ObjectId}

structure Ready (q : Method) (w : World S) : Prop where
  base : NumberHook.Base w q.proto q.symbol
  fn : w.heap.node q.fn = some {}
  holder : w.heap.node q.owner = some (literal q)
  different : q.fn ≠ q.owner

theorem Ready.preserved (h : Ready q w) (e : w.extendsHeap t) : Ready q t :=
  ⟨h.base.preserved e,(e.2 _ _ h.fn).1,(e.2 _ _ h.holder).1,h.different⟩

def allocate (w : World S) (proto : ObjectId) (sym : SymbolId) (n : Number) : Method :=
  ⟨proto,sym,w.heap.nodes.length,(w.push {} none).heap.nodes.length,n⟩

def load (w : World S) (q : Method) := (w.push {} none).push (literal q) none

theorem installed (base : NumberHook.Base w proto sym) (n : Number) :
    let q := allocate w proto sym n
    Ready q (load w q) ∧ w.extendsHeap (load w q) := by
  let q := allocate w proto sym n
  obtain ⟨_,f,_,e⟩ := World.push_state w {} none
  obtain ⟨free,o,_,more⟩ := World.push_state (w.push {} none) (literal q) none
  have kept := World.append e more
  have diff : w.heap.nodes.length ≠ (w.push {} none).heap.nodes.length := by
    intro eq
    rw [← eq,f] at free
    cases free
  exact ⟨⟨base.preserved kept,(more.2 _ _ f).1,o,diff⟩,kept⟩

theorem missing (h : Ready q w) (s : State) :
    Get rejectGetter (tracked w s) q.owner (.symbol q.symbol) (.object q.owner) 2
      (.normal .undef,tracked w s) := by
  obtain ⟨parent,base,no,absent⟩ := h.base
  have node : (tracked w s).node q.owner = some (literal q) := h.holder
  exact ⟨_,Search.parent node rfl rfl (.missing base absent no),.absent⟩

theorem method (h : Ready q w) (s : State) :
    Get rejectGetter (tracked w s) q.owner valueOfKey (.object q.owner) 2
      (.normal (.object q.fn),tracked w s) := by
  have node : (tracked w s).node q.owner = some (literal q) := h.holder
  exact ⟨_,.own (d := .fresh (.object q.fn)) node rfl,.data⟩

def Converts (q : Method) (w : World S) (s t : State) :=
  Exotic.Converts (ops q) q.symbol (tracked w s) (some .number) (.object q.owner)
    (.normal (.primitive (.number q.result)),tracked w t)

theorem converts (h : Ready q w) (step : increment s = some t') : Converts q w s t' := by
  have called : (ops q).call (tracked w s) (.object q.fn) (.object q.owner) [] =
      some (.normal (.primitive (.number q.result)),tracked w t') := by
    dsimp only [ops,tracked]
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩,step]
  exact NumberHook.early (op := ops q) (get_iff.mp (missing h s)) (get_iff.mp (method h s))
    (decide_eq_true rfl) called

theorem one (h : Ready q w) : Converts q w initial once := converts h increment_initial

theorem unique (h : Ready q w) (run : Converts q w initial after) : after = once :=
  congrArg (fun result => result.2.extra) (Exotic.Converts.unique run (one h))

end JsProof.Test262.NumberCounter
