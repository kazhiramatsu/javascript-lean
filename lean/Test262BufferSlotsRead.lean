import Test262BufferSlotsBatch
import Test262BufferSlotsBrand
import Test262RuntimeLex
import Test262Source

/-!
Only complete statements with explicit semicolons are accepted. Each declaration uses
a new inert global name. Every observation and helper use must refer to that binding.
Neither data-dependent property names nor changes to intrinsic bindings are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlots
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Test262.Runtime (Lexeme Tokens)


def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Runtime.Lex.scan false (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "buffer-slots" "unsupported token"

theorem scanned {body ts} (h : lex body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  unfold lex at h
  dsimp only at h
  cases scan : Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => rw [scan] at h; cases h
  | some us => rw [scan] at h; cases h; exact Runtime.Lex.scan_sound scan

namespace Read

def ascii (s : String) := (bytes s).map Char.toNat

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | e :: es, t :: ts => if t.lexeme = e then take es ts else none
  | _ :: _, [] => none

def finish : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def family : String → Option Bool
  | "ArrayBuffer" => some false
  | "SharedArrayBuffer" => some true
  | _ => none

def choose (s : Bool) (key : Text) : Accessor :=
  if key = ascii "byteLength" then .byteLength s
  else if key = ascii "maxByteLength" then .maxByteLength s
  else if key = ascii "resizable" then .resizable
  else if key = ascii "detached" then .detached
  else .growable

def field (s : Bool) (key : Text) : Option Accessor :=
  let k := choose s key
  if k.shared = s ∧ ascii k.name = key then some k else none

theorem named {s t k} (ok : field s t = some k) :
    k.shared = s ∧ ascii k.name = t := by
  unfold field at ok
  dsimp only at ok
  split at ok
  · cases ok; assumption
  · cases ok

def value : Tokens → Option (Datum × Tokens)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.number n,_⟩ :: ts => some (.number (.ofNat n),ts)
  | _ => none

def same (name : String) (s : Bool) (ts : Tokens) : Option (Accessor × Datum × Tokens) := do
  let ⟨.word key,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot] ts | none
  let k ← field s (ascii key)
  let (v,r) ← value (← take [.comma] r)
  return (k,v,← finish r)

def options : Tokens → Option (Option Nat × Tokens)
  | ⟨.comma,_⟩ :: ts => do
    let ⟨.number n,_⟩ :: r ← take [.lc,.word "maxByteLength",.colon] ts | none
    guard (n ≤ 65536)
    return (some n,← take [.rc,.rp,.semi] r)
  | ts => do return (none,← take [.rp,.semi] ts)

def detached (name : String) (s : Bool) (ts : Tokens) : Option (Accessor × Datum × Tokens) := do
  guard (!s)
  same name s (← take [.word "$DETACHBUFFER",.lp,.word name,.rp,.semi] ts)

def group (ts : Tokens) : Option (Group × Tokens) := do
  let ⟨.word name,_⟩ :: r ← take [.word "var"] ts | none
  guard (["ab","ab1","ab2","ab3","sab","sab1","sab2","sab3"].contains name)
  let ⟨.word ctor,_⟩ :: r ← take [.eq,.word "new"] r | none
  let s ← family ctor
  let ⟨.number n,_⟩ :: r ← take [.lp] r | none
  guard (n ≤ 65536)
  let (m,r) ← options r
  if let some (k,b,r) := same name s r then
    if let some (j,a,r) := detached name s r then
      guard (k = j)
      return (⟨name,k,n,m,some b,some a⟩,r)
    return (⟨name,k,n,m,some b,none⟩,r)
  let (k,a,r) ← detached name s r
  return (⟨name,k,n,m,none,some a⟩,r)

def groups (seen : List String) : Nat → Tokens → Option (List Group)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, ts@(_ :: _) => do
    let (g,r) ← group ts
    guard (!seen.contains g.binding)
    return g :: (← groups (g.binding :: seen) fuel r)

end Read

end JsProof.Test262.BufferSlots
