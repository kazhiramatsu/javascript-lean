import Test262LiteralProtoMethod
import Test262LiteralProtoRead
import ObjectPrototypeAPI

/-!
Direct descriptor calls preserve the descriptor object as receiver. The final heap after the prototype link contains the installed throwing setter and no setter call. Ordinary object fields can shadow non-writable data properties without changing the parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
open Values (Text)
open Objects (Heap Object Descriptor ObjectId Key)
open GeneratorMeta (num flag key ascii fn unpack repack objectProto functionProto)
open LiteralMethod (Probe Closure Registry fresh own value retrieve)
open Objects.Properties (Fields Applied)
structure Result where
  heap : Store
  owner : ObjectId
  probes : List Probe

def shadow (old : Nat) (first : Option Nat) (v : Nat) (expect : Option Nat) : Option Result := do
  let label := if first.isSome then "prop2" else "prop"
  let h ← inherited label old
  let (i,t) := h.allocate fresh
  let t ← match first with
    | none => some t
    | some x => field t i false (ascii "prop1") (num x)
  let t ← field t i false (ascii label) (num v)
  let ownCheck := Probe.truth (own t i (key label)).isSome
  match expect with
  | none => pure ⟨t,i,[ownCheck]⟩
  | some n =>
    let (.normal answer,u) ← Objects.get calls t i (key label) (.object i) t.nodes.length | none
    pure ⟨u,i,[ownCheck,.same answer (num n)]⟩

def bypass (msg : Text) : Option Result := do
  let h ← poisoned msg
  let (p,h) := h.allocate fresh
  let (i,h) := h.allocate fresh
  let t ← field h i false proto (.object p)
  let o ← t.node i
  pure ⟨t,i,[.truth (o.own magic).isNone,.same (Objects.Prototypes.encode o.prototype) (.object p)]⟩

def direct (strict : Bool) (g s expectG expectS : Nat) : Option Result := do
  let (i,h) ← repeated strict g s
  let (j,t) ← descriptor h i
  let (x,t) ← call t j .getter
  let (y,t) ← call t j .setter
  pure ⟨t,i,[.same x (num expectG),.same y (num expectS)]⟩

def execute (strict : Bool) : Program → Option Result
  | .readonly old first v expect => shadow old first v expect
  | .poison msg => bypass msg
  | .repeated g s x y => direct strict g s x y

def run (strict : Bool) (p : Program) : Option Result := do
  let r ← execute strict p
  guard (LiteralMethod.matchesAll r.probes)
  pure r

def Runs (strict : Bool) (p : Program) (r : Result) :=
  execute strict p = some r ∧ ∀ probe ∈ r.probes, Probe.Holds probe

theorem run_iff {strict p r} : run strict p = some r ↔ Runs strict p r := by
  constructor
  · intro ok
    obtain ⟨_,done,ok⟩ := unpack ok
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    exact ⟨done,LiteralMethod.every.mp (GeneratorMeta.guarded yes)⟩
  · rintro ⟨done,checks⟩
    have all := LiteralMethod.every.mpr checks
    exact repack done (repack (show guard (LiteralMethod.matchesAll r.probes = true) = some () by
      rw [all]; rfl) rfl)

theorem bypassed {msg strict r} (ok : Runs strict (.poison msg) r) :
    ∃ f p, r.heap.extra.trace = [] ∧ r.heap.extra.poison = some (f,msg) ∧
      own r.heap objectProto magic = some (.accessor (some legacyGet) (some f) false true) ∧
      r.heap.node r.owner = some {prototype := some p} ∧
      r.heap.node p = some fresh ∧ own r.heap r.owner magic = none := by
  have closed : bypass msg = some _ := rfl
  have done : bypass msg = some r := ok.1
  rw [closed] at done
  cases done
  exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem from_calls {strict g s x y r} (ok : Runs strict (.repeated g s x y) r) :
    ∃ h t u j, repeated strict g s = some (r.owner,h) ∧
      descriptor h r.owner = some (j,t) ∧
      call t j .getter = some (num x,u) ∧ call u j .setter = some (num y,r.heap) := by
  have ran : direct strict g s x y = some r := ok.1
  obtain ⟨⟨i,h⟩,built,ran⟩ := unpack ran
  obtain ⟨⟨j,t⟩,d,ran⟩ := unpack ran
  obtain ⟨⟨a,u⟩,get,ran⟩ := unpack ran
  obtain ⟨⟨b,v⟩,set,ran⟩ := unpack ran
  cases ran
  have first : a = num x := ok.2 _ (.head _)
  have last : b = num y := ok.2 _ (.tail _ (.head _))
  subst a
  subst b
  exact ⟨h,t,u,j,built,d,get,set⟩

end JsProof.Test262.LiteralProto
