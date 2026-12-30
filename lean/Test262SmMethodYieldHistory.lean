import Test262SmMethodYieldBody

/-!
Any three accepted next requests yield the two source numbers and then the original literal object. Invert the actual generator traces to recover both definitions, including the supplied keys and the precise point of each write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open GeneratorControl (Flow)

def sent (t : Test) : V := .primitive (.text t.sent)

theorem emitted {s v j u o k n tail}
    (form : s.phase.continueWith v = (.perform (.define (.object o)
      (.primitive (.text k)) n) tail : Body))
    (ok : GeneratorPause.Observed host make s v (.normal j,u)) :
    ∃ t, Written s.store o (.string k) (num n) t := by
  obtain ⟨r,trace,_⟩ := ok
  rw [form] at trace
  cases trace with
  | step hit _ =>
    obtain ⟨_,put,_⟩ := unpack hit
    exact ⟨_,put_iff.mp put⟩

structure History (i : Nat) (h : Store) (r : Row) (a b c : Nat) (u w z : State) : Prop where
  one : Advanced i (Starts r h) .undef a u
  two : Advanced i u (sent r.left) b w
  three : Advanced i w (sent r.right) c z

def Effects (h : Store) (r : Row) (a b c : Nat) (u w z : State) :=
  ∃ t f,
    u.phase.status = .suspendedYield ∧ w.phase.status = .suspendedYield ∧
    z.phase.status = .completed ∧
    IteratorResult.Created (fresh h) 0 (num r.first.pause) false a u.store ∧
    Written u.store h.nodes.length (.string r.left.sent) (num r.first.literal) t ∧
    IteratorResult.Created t 0 (num r.second.pause) false b w.store ∧
    Written w.store h.nodes.length (.string r.right.sent) (num r.second.literal) f ∧
    IteratorResult.Created f 0 (.object h.nodes.length) true c z.store

theorem History.effects {i h r a b c u w z}
    (ok : History i h r a b c u w z) : Effects h r a b c u w z := by
  obtain ⟨one,two,three⟩ := ok
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (one.trace.unique (initial r h .undef).1)
  cases Objects.Completion.normal.inj eq₁
  cases eq₂
  obtain ⟨t,write⟩ := emitted (o:=h.nodes.length) (k:=r.left.sent) (n:=r.first.literal)
    (tail:=fun _ => yielding (num r.second.pause) (last r (.object h.nodes.length))) rfl two.trace
  have got := second r h r.left.sent write
  obtain ⟨eq₃,eq₄⟩ := Prod.mk.inj (two.trace.unique got.1)
  cases Objects.Completion.normal.inj eq₃
  cases eq₄
  obtain ⟨f,written⟩ := emitted (o:=h.nodes.length) (k:=r.right.sent) (n:=r.second.literal)
    (tail:=fun _ => .stop (.returned (.object h.nodes.length))) rfl three.trace
  have ended := returned r h.nodes.length t r.right.sent written
  obtain ⟨eq₅,eq₆⟩ := Prod.mk.inj (three.trace.unique ended.1)
  cases Objects.Completion.normal.inj eq₅
  cases eq₆
  exact ⟨t,f,rfl,rfl,rfl,(initial r h .undef).2.2,write,got.2,written,ended.2⟩

def report (s : State) (i : Nat) (t : Test) : Option Unit := do
  let () ← verify s.store i "done" (flag t.done)
  verify s.store i "value" (num t.value)

def Reported (s : State) (i : Nat) (t : Test) :=
  Indexed.read s.store i IteratorResult.doneKey = some (flag t.done) ∧
  Indexed.read s.store i IteratorResult.valueKey = some (num t.value)

theorem report_iff {s i t} : report s i t = some () ↔ Reported s i t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,done,value⟩ := unpack ok
    exact ⟨verify_iff.mp done,verify_iff.mp value⟩
  · rintro ⟨done,value⟩
    exact repack (verify_iff.mpr done) (verify_iff.mpr value)

def inspect (s : State) (i o : Nat) (v : Reading) : Option Unit := do
  let () ← verify s.store i "value" (.object o)
  verify s.store o v.name (num v.expected)

def Inspected (s : State) (i o : Nat) (v : Reading) :=
  Indexed.read s.store i IteratorResult.valueKey = some (.object o) ∧
  Indexed.read s.store o (key v.name) = some (num v.expected)

theorem inspect_iff {s i o v} : inspect s i o v = some () ↔ Inspected s i o v := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,value,seen⟩ := unpack ok
    exact ⟨verify_iff.mp value,verify_iff.mp seen⟩
  · rintro ⟨value,seen⟩
    exact repack (verify_iff.mpr value) (verify_iff.mpr seen)

def iterate (r : Row) (i : Nat) (h : Store) : Option Store := do
  let (a,u) ← next i (Starts r h) .undef
  let () ← report u a r.left
  let (b,w) ← next i u (sent r.left)
  let () ← report w b r.right
  let (c,z) ← next i w (sent r.right)
  let () ← verify z.store c "done" (flag r.completed)
  let () ← inspect z c h.nodes.length r.inspect
  let () ← inspect z c h.nodes.length r.other
  pure z.store

def Iterated (r : Row) (i : Nat) (h t : Store) :=
  ∃ a b c u w z, History i h r a b c u w z ∧
    Reported u a r.left ∧ Reported w b r.right ∧
    Indexed.read z.store c IteratorResult.doneKey = some (flag r.completed) ∧
    Inspected z c h.nodes.length r.inspect ∧ Inspected z c h.nodes.length r.other ∧ t = z.store

theorem iterate_iff {r i h t} : iterate r i h = some t ↔ Iterated r i h t := by
  constructor
  · intro ok
    obtain ⟨⟨a,u⟩,one,ok⟩ := unpack ok
    obtain ⟨⟨⟩,left,ok⟩ := unpack ok
    obtain ⟨⟨b,w⟩,two,ok⟩ := unpack ok
    obtain ⟨⟨⟩,right,ok⟩ := unpack ok
    obtain ⟨⟨c,z⟩,three,ok⟩ := unpack ok
    obtain ⟨⟨⟩,done,ok⟩ := unpack ok
    obtain ⟨⟨⟩,see,ok⟩ := unpack ok
    obtain ⟨⟨⟩,other,eq⟩ := unpack ok
    cases eq
    exact ⟨a,b,c,u,w,z,⟨next_iff.mp one,next_iff.mp two,next_iff.mp three⟩,
      report_iff.mp left,report_iff.mp right,verify_iff.mp done,inspect_iff.mp see,
      inspect_iff.mp other,rfl⟩
  · rintro ⟨_,_,_,_,_,_,⟨one,two,three⟩,left,right,done,see,other,rfl⟩
    exact repack (next_iff.mpr one) (repack (report_iff.mpr left)
      (repack (next_iff.mpr two) (repack (report_iff.mpr right)
      (repack (next_iff.mpr three) (repack (verify_iff.mpr done)
      (repack (inspect_iff.mpr see) (repack (inspect_iff.mpr other) rfl)))))))

end JsProof.Test262.SmMethodYield
