import Test262LexicalCaptureCell
import Test262GeneratorMetaRealm

/-!
Projected global object and reachable functions. The two function objects have different identities even if their captured addresses coincide. Only the var version exposes x as an own property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalCapture
open ForOf.Lexical (Atom)
open GeneratorMeta (fn key functionProto num str)

def slot (name : String) (v : Atom) : Objects.Key × Objects.Descriptor :=
  (key name,.data v true true false)

def global (p : Input) : Objects.Object :=
  let pair := [slot "probeBefore" (.object 3), slot "probeInside" (.object 4)]
  match p.kind with
  | .late => {properties := [slot "probe" (.object 4)]}
  | .lexical => {properties := pair}
  | .shared => {properties := slot "x" p.inner :: pair}

def innerName (k : Kind) := if k = .late then "probe" else "probeInside"

def heap (p : Input) : Objects.Heap Unit :=
  ⟨[global p,{},{},fn functionProto "probeBefore" 0,fn functionProto (innerName p.kind) 0],()⟩

def noCall : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

theorem descriptors (p : Input) :
    (global p).own (key "x") =
      (if p.kind = .shared then some (.data p.inner true true false) else none) ∧
    (global p).own (key "probeBefore") =
      (if p.kind = .late then none else some (.data (.object 3) true true false)) ∧
    (global p).own (key (innerName p.kind)) = some (.data (.object 4) true true false) := by
  obtain ⟨kind,x,y⟩ := p
  cases kind <;> exact ⟨rfl,rfl,rfl⟩

theorem inner (p : Input) :
    Objects.Get noCall (heap p) 0 (key (innerName p.kind)) (.object 0) 1
      (.normal (.object 4),heap p) :=
  ⟨some ⟨0,.data (.object 4) true true false⟩,.own rfl (descriptors p).2.2,.data⟩

theorem before_probe (p : Input) (present : p.kind ≠ .late) :
    Objects.Get noCall (heap p) 0 (key "probeBefore") (.object 0) 1
      (.normal (.object 3),heap p) := by
  have found := (descriptors p).2.1
  rw [ite_eq_right present] at found
  exact ⟨some ⟨0,.data (.object 3) true true false⟩,.own rfl found,.data⟩

theorem metadata (name : String) :
    (fn functionProto name 0).own (key "name") = some (.data (str name) false false true) ∧
    (fn functionProto name 0).own (key "length") = some (.data (num 0) false false true) :=
  ⟨rfl,rfl⟩

theorem object_x (p : Input) (shared : p.kind = .shared) :
    Objects.Get noCall (heap p) 0 (key "x") (.object 0) 1 (.normal p.inner,heap p) := by
  have found := (descriptors p).1
  rw [ite_eq_left shared] at found
  exact ⟨some ⟨0,.data p.inner true true false⟩,.own rfl found,.data⟩

end JsProof.Test262.LexicalCapture
