import ObjectBufferLockSlice
import ObjectBufferLockCopy
import ObjectBufferSliceArgs
import Test262BufferCopyPaint

/-!
Stateful valueOf hooks. Only the receiver and the byte store change. Each observable resize performs a genuine Resize step in the current world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

inductive Mark where
  | start | stop | resize (size : Nat) | detach | species (length : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure World where
  data : Bytes
  log : List Mark

def resize (n : Nat) (b : Buffer) (s : World) : Option (Buffer × World) := do
  let ⟨.array old (some m),false⟩ := b | none
  let .ok k := toIndex (.ofNat n) | none
  let (true,t) := Resizable.resize 0 ⟨old,m,s.data⟩ k true | none
  return (⟨Slots.project t,false⟩,⟨t.data,s.log ++ [.resize k]⟩)

theorem resized {n old m s t u}
    (ok : resize n (Lock.receiver old (some m)) s = some (t,u)) :
    ∃ k next, toIndex (.ofNat n) = .ok k ∧
      Resizable.Resize 0 ⟨old,m,s.data⟩ k true (true,next) ∧
      t = ⟨Slots.project next,false⟩ ∧ u = ⟨next.data,s.log ++ [.resize k]⟩ := by
  cases converted : toIndex (.ofNat n) with
  | error => simp only [resize,Lock.receiver,converted] at ok; cases ok
  | ok k =>
    cases moved : Resizable.resize 0 ⟨old,m,s.data⟩ k true with
    | mk flag next =>
      cases flag
      · simp only [resize,Lock.receiver,converted,moved] at ok
        cases ok
      · simp only [resize,Lock.receiver,converted,moved] at ok
        cases ok
        exact ⟨k,next,rfl,Resizable.resize_iff.mp moved,rfl,rfl⟩

def action : Mark → Buffer → World → Option (Buffer × World)
  | .resize n,b,s => resize n b s
  | .detach,b,s => do return (← detach b,{s with log := s.log ++ [.detach]})
  | e,b,s => some (b,{s with log := s.log ++ [e]})

def actions : List Mark → Buffer → World → Option (Buffer × World)
  | [], b,s => some (b,s)
  | x::xs,b,s => do
    let (t,u) ← action x b s
    actions xs t u

def supplied (v : Number) : Hook World := fun b s => some (.ok (some v),b,s)

def callback (effects : List Mark) (v : Number) : Hook World := fun b s => do
  let (t,u) ← actions effects b s
  return (.ok (some v),t,u)

def heap (b : Buffer) (s : World) : Heap (Buffer × World) :=
  ⟨[{properties := [(Conversion.valueOfKey,.fresh (.object 1))]},{}],(b,s)⟩

def ops (effects : List Mark) (v : Number) : Strings.Ops (Buffer × World) where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := {
    get := fun h id key => get (fun _ _ _ t => (.typeError,t)) h id key (.object id) 2
    callable := fun _ fn => match fn with | .object 1 => true | _ => false
    call := fun h fn self args =>
      match fn,self,args with
      | .object 1,.object 0,[] => do
        let state ← actions effects h.extra.1 h.extra.2
        return (.normal (.primitive (.number v)),{h with extra := state})
      | _,_,_ => none }

theorem callback_iff {effects v b s out} :
    callback effects v b s = some out ↔
    ∃ t u, actions effects b s = some (t,u) ∧ out = (.ok (some v),t,u) := by
  constructor
  · intro ok
    obtain ⟨⟨t,u⟩,done,eq⟩ := GeneratorMeta.unpack ok
    cases eq
    exact ⟨t,u,done,rfl⟩
  · rintro ⟨t,u,done,rfl⟩
    rw [callback,done]
    rfl

theorem converted {effects v b s t u}
    (ok : actions effects b s = some (t,u)) :
    let o := ops effects v
    Strings.Coerced o (heap b s) (.object 0) .number o.codec.asNumber
      (.normal v,heap t u) := by
  let o := ops effects v
  let y := Objects.Value.primitive (.number v)
  have called : o.conversion.call (heap b s) (.object 1) (.object 0) [] =
      some (.normal y,heap t u) :=
    GeneratorMeta.repack (k := fun (state : Buffer × World) =>
      some (Objects.Completion.normal y,heap state.1 state.2)) ok rfl
  refine Strings.Coerced.value (x := y) ?_ rfl
  exact Conversion.Exotic.FromObject.fallback (t := heap b s) (method := .undef)
    rfl rfl (.immediate (Conversion.Attempts.called (t := heap b s) (v := .object 1)
    (out := (.normal y,heap t u)) rfl rfl called))

end JsProof.Test262.BufferWindow
