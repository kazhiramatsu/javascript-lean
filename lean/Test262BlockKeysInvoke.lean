import Test262BlockKeysCapture
import Test262ObjectBoxValues

/-!
The second loop repeats the enumeration without mutating its source. It creates fresh q bindings after the first loop's p bindings. Read the actual stored function at a[k], invoke it at the current memory and check both operands before advancing k.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

def invoke (a : ObjectId) (h : Realm) : List Text → List Entry → Nat → Memory → Bool
  | [],[],_,_ => true
  | k::ks,(i,f)::fs,n,m =>
      let active := m.bind false (text k)
      decide (lookup m k = some (.normal (text k))) &&
      decide (read h a (Assign.indexKey n) = some (.object i)) &&
      decide (f.invoke active = some (.normal (text k))) &&
      decide (ObjectBox.plus (num n) (num 1) = some (num (n+1))) &&
      invoke a h ks fs (n+1) active
  | _,_,_,_ => false

inductive Compared (a : ObjectId) (h : Realm) :
    List Text → List Entry → Nat → Memory → Prop where
  | nil : Compared a h [] [] n m
  | cons (localRead : lookup m k = some (.normal (text k)))
      (index : read h a (Assign.indexKey n) = some (.object i))
      (call : ForOf.Lexical.Closure.invoke f (m.bind false (text k)) = some (.normal (text k)))
      (advance : ObjectBox.plus (num n) (num 1) = some (num (n+1)))
      (rest : Compared a h ks fs (n+1) (m.bind false (text k))) :
      Compared a h (k::ks) ((i,f)::fs) n m

theorem invoke_iff {a h ks fs n m} : invoke a h ks fs n m = true ↔ Compared a h ks fs n m := by
  induction ks generalizing n m fs with
  | nil =>
    cases fs with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => constructor <;> intro ok <;> cases ok
  | cons k ks ih =>
    cases fs with
    | nil => constructor <;> intro ok <;> cases ok
    | cons e fs =>
      obtain ⟨i,f⟩ := e
      rw [invoke]
      dsimp only
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨⟨⟨⟨localRead,index⟩,call⟩,advance⟩,rest⟩
        exact .cons localRead index call advance rest
      · intro ok
        cases ok with
        | cons localRead index call advance rest =>
          exact ⟨⟨⟨⟨localRead,index⟩,call⟩,advance⟩,rest⟩

theorem Compared.count {a h ks fs n m} (ok : Compared a h ks fs n m) :
    fs.length = ks.length := by
  induction ok with
  | nil => rfl
  | cons _ _ _ _ _ ih => exact congrArg Nat.succ ih

def closureRun (x : Input) : Option Batch := do
  let first ← names x
  let (array,t) := empty EditScripts.initial
  let (h,cells,entries) ← capture array first 0 initial t
  guard (read h array Assign.lengthKey = some (num first.length))
  let second ← names x
  guard (invoke array h second entries 0 cells)
  pure (h,cells,entries)

def target := (empty EditScripts.initial).1

structure Repeated (x : Input) (first second : List Text) (h : Realm)
    (cells : Memory) (fs : List Entry) : Prop where
  keys : Enumerated x first
  written : Saved target first 0 initial (empty EditScripts.initial).2 (h,cells,fs)
  length : read h target Assign.lengthKey = some (num first.length)
  again : Enumerated x second
  called : Compared target h second fs 0 cells

theorem closure_iff {x h cells fs} :
    closureRun x = some (h,cells,fs) ↔ ∃ first second, Repeated x first second h cells fs := by
  constructor
  · intro ok
    obtain ⟨first,walk,ok⟩ := unpack ok
    obtain ⟨⟨u,m,es⟩,saved,ok⟩ := unpack ok
    obtain ⟨_,len,ok⟩ := unpack ok
    obtain ⟨second,again,ok⟩ := unpack ok
    obtain ⟨_,test,ok⟩ := unpack ok
    cases ok
    exact ⟨first,second,names_iff.mp walk,capture_iff.mp saved,allowed len,names_iff.mp again,
      invoke_iff.mp (allowed test)⟩
  · rintro ⟨first,second,w⟩
    exact repack (names_iff.mpr w.keys) (repack (capture_iff.mpr w.written) (repack (permit w.length)
      (repack (names_iff.mpr w.again) (repack (permit (invoke_iff.mpr w.called)) rfl))))

theorem Repeated.correspondence {x first second h cells fs}
    (w : Repeated x first second h cells fs) :
    first = second ∧ fs.length = second.length ∧ first.Nodup ∧
      ForOf.Lexical.invokeList cells (fs.map Prod.snd) = ForOf.Lexical.answers (first.map text) :=
  ⟨w.keys.again w.again,w.called.count,w.keys.exact.1,w.written.recovered⟩

end JsProof.Test262.BlockKeys
