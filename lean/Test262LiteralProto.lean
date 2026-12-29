import Test262LiteralProtoRun

/-!
The original Script is linked to the full lexing and parsing derivation, mode and all asserted values. The repeated getter and setter bodies can return any admitted non-negative literal, independently of the expectations used by the assertions.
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
def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩




theorem observed_descriptor {strict g s x y r} (ok : Runs strict (.repeated g s x y) r) :
    ∃ h t j d f getter n k setter m,
      repeated strict g s = some (r.owner,h) ∧
      own h r.owner magic = some d ∧ IntrinsicOwn.Fresh h t objectProto j d ∧
      retrieve f t.extra.methods = some getter ∧ getter.kind = .getter ∧
      getter.body = some n ∧ num x = num n ∧
      retrieve k t.extra.methods = some setter ∧ setter.kind = .setter ∧
      setter.body = some m ∧ num y = num m ∧
      r.heap.extra.trace = t.extra.trace ++ [.called f j [] .undef (num x),
        .called k j [] .undef (num y)] := by
  obtain ⟨h,t,u,j,built,read,get,set⟩ := from_calls ok
  obtain ⟨d,desc,fresh⟩ := descriptor_fresh read
  obtain ⟨f,gg,n,_,_,fg,gk,gb,gx,rfl⟩ := called get
  obtain ⟨k,ss,m,_,_,fs,sk,sb,sy,eq⟩ := called set
  refine ⟨h,t,j,d,f,gg,n,k,ss,m,built,desc,fresh,fg,gk,gb,gx,fs,sk,sb,sy,?_⟩
  rw [eq]
  change (t.extra.trace ++ _) ++ _ = _
  rw [List.append_assoc]
  rfl

theorem shadow_observed (old x n : Nat) :
    (shadow old none x (some n)).map Result.probes =
      some [.truth true,.same (num x) (num n)] := rfl

end JsProof.Test262.LiteralProto
