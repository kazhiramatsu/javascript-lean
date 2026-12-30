import Test262StringSplitFaultProtocol

/-! Obtain split from String.prototype, then evaluate two calls
through Function.prototype.call. Symbol() supplies a new argument
on each call, after lookup and before the protocol is entered. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)


def entry : RegExpMatch.Lookup := ⟨13,splitKey,splitFn⟩
def via : RegExpMatch.Lookup := ⟨23,callKey,.object intrinsicCall⟩

def through (h : World) : Option (Objects.Value × World) := do
  guard (via.check h)
  StringScripts.atom (.symbol none) h

def Through (h : World) (arg : Objects.Value) (t : World) :=
  via.Read h ∧ StringScripts.atom (.symbol none) h = some (arg,t) ∧
  arg = .symbol (13+h.extra.issued) ∧ t.extra.issued = h.extra.issued+1

theorem through_ok (ok : through h = some (arg,t)) : Through h arg t := by
  unfold through at ok
  obtain ⟨_,look,symbol⟩ := Assign.bind_some_iff.mp ok
  cases symbol
  exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded look),rfl,rfl,rfl⟩

def probe (h : World) (r : ObjectId) (ms : Methods) : Option (World × Methods) := do
  let (i,u,more) ← load [(.splitter,.empty)] h ms
  let (limit,v) ← through u
  let (.normal (some (.primitive .undef)),w) ← gate more (.object r) i limit v | none
  return (w,more)

def Probed (h : World) (r : ObjectId) (ms : Methods) (w : World) (more : Methods) :=
  ∃ i u limit v, Loaded [(.splitter,.empty)] h ms i u more ∧ Through u limit v ∧
    ∀ ed, Strings.Protocol.Executed ed (library more) (input (.object r) i limit) v
      (.normal (some .undef),w)

theorem probed (ok : probe h r ms = some (w,more)) : Probed h r ms w more := by
  obtain ⟨⟨i,u,_⟩,installed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨limit,v⟩,symbol,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,result,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next => cases done; exact ⟨i,u,limit,v,loaded installed,through_ok symbol,both result⟩
  next => cases done

inductive Limit where
  | numeric (n : Nat)
  | argument (fs : Entries)
  deriving Lean.ToExpr

def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def limit : Limit → World → Methods → Option (Objects.Value × World × Methods)
  | .numeric n,h,ms => some (number n,h,ms)
  | .argument fs,h,ms => do
    let (i,t,next) ← load fs h ms
    return (.object i,t,next)

inductive Limited : Limit → World → Methods → Objects.Value → World → Methods → Prop where
  | numeric : Limited (.numeric n) h ms (number n) h ms
  | argument : Loaded fs h ms i t gs → Limited (.argument fs) h ms (.object i) t gs

theorem limited (ok : limit k h ms = some (v,t,gs)) : Limited k h ms v t gs := by
  cases k with
  | numeric => cases ok;exact .numeric
  | argument =>
    obtain ⟨⟨_,_,_⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .argument (loaded made)

end JsProof.Test262.StringSplitFault
