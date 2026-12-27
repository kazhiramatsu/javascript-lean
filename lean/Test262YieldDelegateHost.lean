import Test262YieldDelegateMemory
import Test262BindingIterator

/-!
Closure evaluation, method lookup, argument frames and the ordinary iterator host. A query to an unsupported receiver is outside the profile. An actual JavaScript failure instead produces an abrupt response carrying the post-effect heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

abbrev Reply := Option (Response × Memory)

def End.eval (f : Frame) (h : Memory) : End → Reply
  | .empty => some (.ok .undef,h)
  | .returned a => do return (.ok (← a.eval f h),h)
  | .thrown a => do return (.error (.user (← a.eval f h)),h)
  | .fields entries => do
    let (v,t) ← h.fields f entries
    return (.ok v,t)
  | .indexed list counter _ => do
    guard (!f.owns counter)
    let .object i ← f.lookup h list | none
    let .collection items ← h.role i | none
    let .primitive (.number n) ← h.lookup counter | none
    let .ofNat index ← CallbackScripts.integer n | none
    let v := (Arguments.atIndex items index).getD .undef
    return (.ok v,← Effect.apply f h (.count counter))

def Code.run (code : Code) (h : Memory) (recv : ObjectId) (args : List V) : Reply := do
  let (i,h) := (h.record recv args).alloc .args (Arguments.visible 0 args)
  let f : Frame := {
    localBinding := code.parameter.map fun x => (x,args.head?.getD .undef)
    receiver := some recv
    arguments := some i }
  let t ← YieldDelegate.effects f h code.effects
  code.result.eval f t

def Factory.run (h : Memory) : Factory → Reply
  | .literal items => do
    let (i,t) ← h.literal items
    return (.ok (.object i),t)
  | .returns a => do return (.ok (← a.eval {} h),h)
  | .throws a => do return (.error (.user (← a.eval {} h)),h)

def Memory.read (h : Memory) (i : ObjectId) (k : Field) : Reply := do
  match ← h.role i with
  | .literal | .sequence _ | .iterator _ =>
    let o ← h.heap.node i
    match o.own k.key with
    | some (.data v ..) => return (.ok v,h)
    | some (.accessor (some getter) ..) =>
      let .callback code ← h.role getter | none
      code.run h i []
    | _ => return (.ok .undef,h)
  | _ => none

def Memory.builtin (h : Memory) (items : List V) : ObjectId × Memory :=
  let (method,t) := h.alloc .makeIterator
  t.alloc (.sequence items) (ordinary.put Field.iterator.key (.fresh (.object method)))

def Memory.makeIterator (h : Memory) (i : ObjectId) : Reply := do
  let .sequence items ← h.role i | none
  let (method,t) := h.alloc .advance
  let (it,t) := t.alloc (.iterator items) (ordinary.put Field.next.key (.fresh (.object method)))
  return (.ok (.object it),t)

def Memory.advance (h : Memory) (i : ObjectId) : Reply := do
  let .iterator items ← h.role i | none
  let (v,t) := (h.bind i (.iterator items.tail)).result (items.head?.getD .undef) items.isEmpty
  return (.ok v,t)

def Memory.call (h : Memory) (whereAt : Site) (i : ObjectId) (fn : V) (args : List V) : Reply := do
  let .object j := fn | return (.error (.typeError whereAt),h)
  match ← h.role j with
  | .callback code => code.run h i args
  | .factory code => code.run (h.record i args)
  | .makeIterator => h.makeIterator i
  | .advance => h.advance i
  | _ => return (.error (.typeError whereAt),h)

def host : Host Memory
  | h,.get i k => h.read i k
  | h,.call site i callee args => h.call site i callee args

def stringItem : Destructuring.Value → Option V
  | .str s => some (.primitive (.text s))
  | _ => none

def Source.acquire (h : Memory) : Source → Option (Except Fault (ObjectId × Memory))
  | .name x => do
    guard (x != h.generator.name)
    match h.lookup x with
    | none =>
      guard (Realm.scriptIdentifier x)
      return .error .referenceError
    | some (.object i) => return .ok (i,h)
    | some (.primitive (.text s)) =>
      return .ok (h.builtin (← (Destructuring.textItems s).mapM stringItem))
    | some (.primitive _) => return .error (.typeError .iterator)
    | some (.symbol _) => none
  | .sequence xs => some (.ok (h.builtin (xs.map Objects.Value.primitive)))
  | .text s => do return .ok (h.builtin (← (Destructuring.textItems s).mapM stringItem))
end JsProof.Test262.YieldDelegate
