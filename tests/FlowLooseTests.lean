import FlowSpecs
import Test262Reflexivity

/-! Abstract equality, exact comparisons with BigInt, and paths that skip conversion. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.LooseTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem loose_absent :
    observe "function go(){return null==undefined&&undefined==null&&null==null&&undefined==undefined&&!(null!=undefined)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_zeros :
    observe "function go(){return 0!=-1&&0==-0&&0n==0&&0n==-0&&''==0&&false==0&&false==0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_booleans :
    observe "function go(){return true==1&&true=='1'&&1n==true&&false!=true&&false!='false'&&'true'!=true&&null!=false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_numeric_string :
    observe "function go(){return '42'==42&&'042'==42&&' 42 '==42&&0x2a=='0x2a'&&'-0'==0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_string_pair :
    observe "function go(){return '0'!=''&&'01'!='1'&&'0x0'!='0'&&'a'=='a'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_text_big :
    observe "function go(){return '001'==1n&&'1'==1n&&1n=='0b1'&&0x10n=='0x10'&&+'5'==5n&&'  '==0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_invalid_integer :
    observe "function go(){return '1.0'!=1n&&1n!='1e0'&&1n!='1n'&&'0_0'!=0n&&'-0x10'!=-16n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_signed :
    observe "function go(){return -1n=='-1'&&' +0 '==0n&&-2=='-02'&&0n=='-0'&&'  -6  '==-6n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_exact :
    observe "function go(){return 9_007_199_254_740_993n!=9_007_199_254_740_993&&9_007_199_254_740_992n==9_007_199_254_740_993}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_tiny :
    observe "function go(){return 5e-324!=0n&&0n!=5e-324&&0n==1e-400&&-0.1!=0n&&-1n!=-1.1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_infinities :
    observe "function go(){return 1/0=='Infinity'&&'-Infinity'==-1/0&&1/0!=100000000000000000000000n&&0n!=-1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_nan :
    observe "function go(){const n=0/0;return n!=n&&n!=false&&'NaN'!=n&&n!=0n&&n!=null&&n!=undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_symbol :
    observe "function go(){const s=Symbol.toPrimitive;return s==s&&s!=Symbol.toStringTag&&s!=0&&s!=false&&'Symbol(Symbol.toPrimitive)'!=s}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_null_other :
    observe "function go(){return undefined!=0&&0n!=null&&''!=undefined&&null!=Symbol.hasInstance&&null!=0/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_strict :
    observe "function go(){return 1n==1&&1n!==1&&true=='1'&&true!=='1'&&0==''&&0!==''&&null==undefined&&null!==undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_prec :
    observe "function go(){return 1+2=='3'&&('x'!='y')==true&&1==2<3&&(1==true==1)&&1!=='1'==true}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_identity :
    observe "function go(){const t={valueOf(){throw 1}};const a={valueOf(){throw 2}};return t==t&&t!=a&&a!=t&&a==a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_null_object :
    observe "function go(){const a={[Symbol.toPrimitive](){throw 9}};return a!=null&&a!=undefined&&null!=a&&undefined!=a&&!(a==null)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_null_callable :
    observe "function go(){const f=function(){};return f!=null&&undefined!=f&&f==f&&f!={}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_null_proxy :
    observe "function go(){const p=Proxy.revocable({},{});p.revoke();return p.proxy!=null&&p.proxy==p.proxy&&p.proxy!={}&&undefined!=p.proxy}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_proxy_reads :
    observe "function go(){let n=0;const p=new Proxy({},{get(){n++;throw n}});return p!=null&&p!=undefined&&p!={}&&p==p&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loose_revoked :
    observe "function go(){const p=Proxy.revocable({},{});p.revoke();return p.proxy==0}" =
      .done (.error .typeError) := by kernel_rfl

end JsProof.Flow.LooseTests

#print axioms JsProof.Flow.LooseTests.loose_absent
#print axioms JsProof.Flow.LooseTests.loose_zeros
#print axioms JsProof.Flow.LooseTests.loose_booleans
#print axioms JsProof.Flow.LooseTests.loose_numeric_string
#print axioms JsProof.Flow.LooseTests.loose_string_pair
#print axioms JsProof.Flow.LooseTests.loose_text_big
#print axioms JsProof.Flow.LooseTests.loose_invalid_integer
#print axioms JsProof.Flow.LooseTests.loose_signed
#print axioms JsProof.Flow.LooseTests.loose_exact
#print axioms JsProof.Flow.LooseTests.loose_tiny
#print axioms JsProof.Flow.LooseTests.loose_infinities
#print axioms JsProof.Flow.LooseTests.loose_nan
#print axioms JsProof.Flow.LooseTests.loose_symbol
#print axioms JsProof.Flow.LooseTests.loose_null_other
#print axioms JsProof.Flow.LooseTests.loose_strict
#print axioms JsProof.Flow.LooseTests.loose_prec
#print axioms JsProof.Flow.LooseTests.loose_identity
#print axioms JsProof.Flow.LooseTests.loose_null_object
#print axioms JsProof.Flow.LooseTests.loose_null_callable
#print axioms JsProof.Flow.LooseTests.loose_null_proxy
#print axioms JsProof.Flow.LooseTests.loose_proxy_reads
#print axioms JsProof.Flow.LooseTests.loose_revoked
