import Test262EvalArgumentsFrame

/-!
The first text is evaluated after the complete list has been collected. An arbitrary second string can neither replace that text nor change the stored value. Empty spread preserves the position of an ordinary first argument while making a final iterator step. The inner caller receives an update to its own x cell and the global cell is unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

def updated (h : Store) (n : Nat) : Store :=
  {h with extra := {h.extra with localX := some (num n)}}

def completedWorld (strict : Bool) (a : Inputs) (outer inner : Text) (n : Nat) :=
  updated (stepped (start strict (scopedX outer inner)) a.stream) n

def decoded (s : Text) (n : Nat) :=
  EvalResult.Inner.decode s = some (.body false (.store .varX n))

theorem innerSource {s n} (ok : decoded s n) :
    AnnexConflict.Decoded EvalResult.Inner.read [s] (.store .varX n) := by
  obtain ⟨q,eq,yes⟩ := EvalResult.Inner.decoded ok
  cases eq
  exact yes

theorem localWrite {a : Inputs} {n : Nat} (source : decoded a.first n)
    (strict : Bool) (outer inner : Text) (want count : Nat) (after : Text) :
    invoke strict (.scope a outer inner want after count) =
      some (.evaluated (.normal (num n)),completedWorld strict a outer inner n) :=
  firstOnly (argumentOrder (start strict (scopedX outer inner)) a)
    (EvalResult.perform_iff.mp (EvalResult.completed (e:=engine) (c:=.normal (num n)) source rfl))

theorem localEffects (strict : Bool) (a : Inputs) (outer inner : Text) (n : Nat) :
    let h := completedWorld strict a outer inner n
    h.extra.globalX = some (text outer) ∧ h.extra.localX = some (num n) ∧
      h.extra.calls = a.stream.length + 1 ∧ h.extra.reads = a.stream.length := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem leading_eq_trailing (strict : Bool) (outer inner src : Text) (want count : Nat)
    (after : Text) :
    invoke strict (.scope (.leading src) outer inner want after count) =
      invoke strict (.scope (.trailing src) outer inner want after count) := by
  have a := Objects.CallSequence.collect_iff.mpr
    (argumentOrder (start strict (scopedX outer inner)) (.leading src))
  have b := Objects.CallSequence.collect_iff.mpr
    (argumentOrder (start strict (scopedX outer inner)) (.trailing src))
  unfold invoke
  rw [Program.env,Program.args,Program.env,Program.args,beginEval,beginEval,a,b]
  rfl

def globalWrite (strict : Bool) (n : Nat) :=
  start strict {globalX := some (num n)}

theorem firstStored {x n} (ok : decoded x n) (y : Text) (strict : Bool) (expected : Nat) :
    invoke strict (.first x y expected) =
      some (.evaluated (.normal (num n)),globalWrite strict n) :=
  firstOnly (.next (vs:=[text x]) rfl (.next (vs:=[text y]) rfl .done))
    (EvalResult.perform_iff.mp (EvalResult.completed (e:=engine) (c:=.normal (num n)) ok rfl))

theorem exhausted (strict : Bool) (expected : Nat) :
    invoke strict (.exhausted expected) =
      some (.evaluated (.normal .undef),stepped (start strict {}) []) :=
  noValues (.next (spreadRuns (start strict {}) []) .done) engine true strict

theorem missing (strict : Bool) :
    let h := start strict {}
    let t := (h.allocate {prototype := some 17}).2
    invoke strict .abrupt = some (.evaluated (.thrown (.object h.nodes.length)),t) :=
  argumentsThrow (args:=[single forgotten]) (.thrown rfl) engine true strict []

theorem omitted (strict : Bool) :
    invoke strict .empty = some (.evaluated (.normal .undef),start strict {}) :=
  noValues .done engine true strict

end JsProof.Test262.EvalArguments
