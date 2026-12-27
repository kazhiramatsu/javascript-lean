import ObjectToDescriptor
import Test262GeneratorMethodState

/-!
A reduction step executes one operation or returns at fallthrough.
Delegation pushes the caller, while returning to a waiting caller does
not deliver a public done result. Only a running iterator can cause
the re-entrance error. Unsupported operations yield no derivation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

def fire (h : Memory) (f : Frame) (ps : List Frame) : Op → Option Move
  | .load e => do return .more ⟨h,f.push (← e.eval h f),ps⟩
  | .drop => do
    let _::tail := f.stack | none
    return .more ⟨h,{f with stack := tail},ps⟩
  | .pause => do
    let v::tail := f.stack | none
    return .exit ⟨h,.suspendedYield {f with stack := tail} ps,.normal ⟨v,false⟩⟩
  | .finish => do
    let v::_ := f.stack | none
    return leave h v ps
  | .add => do
    let b::a::tail := f.stack | none
    let v ← plus a b
    return .more ⟨h,{f with stack := v::tail},ps⟩
  | .choose y n => do
    let v::tail := f.stack | none
    let p := if Objects.Properties.truthy v then y else n
    return .more ⟨h,{f with stack := tail,code := p.compile ++ f.code},ps⟩
  | .delegate x => do
    guard (position x f.params = none)
    let d ← h.resolve ⟨.binding,x⟩
    return .more ⟨h,d.enter h.strict [],f::ps⟩
  | .write i v => do return .more ⟨h,← f.write i (.primitive v),ps⟩
  | .store x => do
    let v::tail := f.stack | none
    guard (position x f.params = none)
    let a ← h.assign x v
    return .more ⟨a,{f with stack := tail},ps⟩
  | .reenter x _ => do
    guard (position x f.params = none)
    let .executing ← h.iterator x | none
    return abrupt h
  | .caught v => some (.more ⟨h,f.push (.primitive v),ps⟩)

def tick (s : Running) : Option Move :=
  match s.frame.code with
  | [] => some (leave s.memory .undef s.parents)
  | op::tail => fire s.memory {s.frame with code := tail} s.parents op

def drive : Nat → Running → Option Boundary
  | 0,_ => none
  | fuel+1,s => do
    match ← tick s with
    | .exit result => return result
    | .more next => drive fuel next

inductive Fire (h : Memory) (f : Frame) (ps : List Frame) : Op → Move → Prop where
  | load : Scalar.eval h f e = some v →
      Fire h f ps (.load e) (.more ⟨h,f.push v,ps⟩)
  | drop : f.stack = v::tail →
      Fire h f ps .drop (.more ⟨h,{f with stack := tail},ps⟩)
  | pause : f.stack = v::tail →
      Fire h f ps .pause (.exit ⟨h,.suspendedYield {f with stack := tail} ps,.normal ⟨v,false⟩⟩)
  | finish : f.stack = v::tail → Fire h f ps .finish (leave h v ps)
  | add : f.stack = b::a::tail → plus a b = some v →
      Fire h f ps .add (.more ⟨h,{f with stack := v::tail},ps⟩)
  | choose : f.stack = v::tail → p = (if Objects.Properties.truthy v then y else n) →
      Fire h f ps (.choose y n)
        (.more ⟨h,{f with stack := tail,code := Pause.compile p ++ f.code},ps⟩)
  | delegate : position x f.params = none → h.resolve ⟨.binding,x⟩ = some d →
      d.path = ⟨.binding,x⟩ →
      Fire h f ps (.delegate x) (.more ⟨h,d.enter h.strict [],f::ps⟩)
  | write : f.write i (.primitive v) = some t → Fire h f ps (.write i v) (.more ⟨h,t,ps⟩)
  | store : f.stack = v::tail → position x f.params = none → h.assign x v = some a →
      Fire h f ps (.store x) (.more ⟨a,{f with stack := tail},ps⟩)
  | reenter : position x f.params = none → h.iterator x = some .executing →
      Fire h f ps (.reenter x sent) (abrupt h)
  | caught : Fire h f ps (.caught v) (.more ⟨h,f.push (.primitive v),ps⟩)

inductive Tick (s : Running) : Move → Prop where
  | falloff : s.frame.code = [] → Tick s (leave s.memory .undef s.parents)
  | run : s.frame.code = op::tail →
      Fire s.memory {s.frame with code := tail} s.parents op out → Tick s out

inductive Journey : Running → Boundary → Prop where
  | stop : Tick s (.exit r) → Journey s r
  | step : Tick s (.more next) → Journey next r → Journey s r
end JsProof.Test262.GeneratorMethod
