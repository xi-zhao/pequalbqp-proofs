import PEqualBQP.Defs
namespace PEqualBQP.Outside.L_child_03ebf813f14731236e7c6e5469286ab416ac9ef37cea41bd95da1f6aa30b368a
noncomputable section
open PEqualBQP PEqualBQP.UniformLanguages Turing Finset
open List (append_nil reverseRecOn mem_map replicate finRange)
open TM0 (step init Cfg)
open Tape (mk' mk₁ mk₂ right₀ write move)
open ListBlank (append cons_mk cons_head_tail)
open Complex (normSq)
abbrev N:=Bool.true
abbrev dV:=Bool.false
abbrev D{α}(a:α):=Option.some a
abbrev dW{α}:=@Option.none α
abbrev X:=field
abbrev Y{α}:=@List.reverse α
abbrev ej{w}:=@QGate.code w
abbrev ek:=TM0.Machine
abbrev el:=@List.append_assoc
abbrev em:=@List.replicate_succ
abbrev en:=@List.replicate_succ'
abbrev eo:=@List.replicate_append_replicate
abbrev ep:=@List.flatMap_cons
abbrev er:=@List.flatMap_map
abbrev es:=@List.length_cons
abbrev et:=@List.length_append
abbrev eu:=@List.length_replicate
abbrev ev:=@List.range_succ
abbrev ew:=@List.flatMap_congr
abbrev ex:=@List.foldl_cons
abbrev ey:=@List.foldl_nil
abbrev ez:=@List.mem_cons
abbrev eA:=@List.not_mem_nil
abbrev eB:=@Matrix.of_apply
abbrev eC:=Nat.one_le_pow
abbrev eD{n:ℕ}(h:n≠0)(m:ℕ):=Nat.le_self_pow h m
abbrev eE:=Nat.mul_pow
abbrev eF:=Nat.succ_mul
abbrev eG{α}{β:α->Sort*}[DecidableEq α]{a' a:α}(h:a'≠a):=Function.update_of_ne (β:=β) h
abbrev eH{α β:Type*}[DecidableEq α](f:α->β)(a:α)(b:β)(x:α):=Function.update_apply f a b x
abbrev eI{α β:Type*}[DecidableEq α]{a:α}(b c:β)(f:α->β):=Function.update_idem (a:=a) b c f
abbrev eJ{α}{β:α->Sort*}[DecidableEq α](f:∀ a,β a)(a:α)(b:β a):=Function.update_self a b f
abbrev eK:=@Function.iterate_succ_apply
abbrev eL:=@Turing.ListBlank.append_assoc
abbrev eM{Γ}[Inhabited Γ]:=@Turing.ListBlank.append_mk Γ _
abbrev eN{m n:ℕ}(h:m<=n):=Nat.lt_succ_of_le h
abbrev eO:=Nat.lt_succ_self
abbrev eP:=Nat.le_succ
abbrev eQ:=Nat.succ_pos
abbrev eR{m n:ℕ}(k:ℕ)(h:m<=n):=Nat.mul_le_mul_right k h
abbrev eS{m n:ℕ}(k:ℕ)(h:m<=n):=Nat.mul_le_mul_left k h
abbrev eT(m:ℕ){n:ℕ}(h:0<n):=Nat.le_mul_of_pos_right m h
abbrev eU:=Nat.add_mul
abbrev eV:=Nat.one_mul
abbrev eX:=Nat.add_comm
abbrev eY:=Nat.add_assoc
abbrev eZ{a:ℕ}(ha:0<a){m n:ℕ}(h:m<=n):=Nat.pow_le_pow_right ha h
abbrev f0{a b:ℕ}(h:a<=b)(k:ℕ):=Nat.pow_le_pow_left h k
abbrev f1:=@Option.bind_some
abbrev f2:=@Option.some.injEq
abbrev f3{α}[Fintype α](a:α):=Finset.mem_univ a
abbrev f4{n}{a b:Fin n}:=@Fin.ext n a b
abbrev f5{α}[Preorder α]{a b c:α}:=@le_trans α _ a b c
abbrev f6{α}[Preorder α]{a:α}:=@le_rfl α _ a
abbrev f7{α β}{a b:α}:=@congrArg α β a b
abbrev f8:=@dite_true
abbrev f9:=@dite_false
abbrev fa:=@ite_true
abbrev fb:=@ite_false
abbrev fc:=QGate
abbrev fd:=Word
abbrev fe:=Bits
abbrev ff:=Bool
abbrev fh:=Inhabited
abbrev fi:=List
abbrev fj:=Fin
abbrev V{α β:Type*}[DecidableEq α]:=@Function.update α (λ _=>β) _
lemma aK{α β:Type*}[DecidableEq α](f:α->β)(a:α)(b:β)(x:α):V f a b x=if x=a then b else f x:=eH f a b x
@[simp] lemma dI{α β:Type*}[DecidableEq α](f:α->β)(a:α)(b:β):V f a b a=b:=eJ _ _ _
@[simp] lemma dQ{α β:Type*}[DecidableEq α](f:α->β){a x:α}(h:x≠a)(b:β):V f a b x=f x:=eG h _ _
@[simp] lemma dJ{α β:Type*}[DecidableEq α](f:α->β)(a:α)(b c:β):V (V f a b) a c=V f a c:=eI _ _ _
lemma cW{α}{p:Prop}[Decidable p]{a b:α}(h:p):(if p then a else b)=a:=ite_eq_left_iff.mpr λ c=>absurd h c
lemma ce{α}{p:Prop}[Decidable p]{a b:α}(h:¬p):(if p then a else b)=b:=ite_eq_right_iff.mpr λ c=>absurd c h
lemma dt{α}{p:Prop}[Decidable p]{a:p->α}{b:¬p->α}(h:p):(if c:p then a c else b c)=a h:=by split_ifs;rfl
lemma d5{α}{p:Prop}[Decidable p]{a:p->α}{b:¬p->α}(h:¬p):(if c:p then a c else b c)=b h:=by split_ifs;rfl
lemma dj{α}(f:α->α)(x:α):f^[2] x=f (f x):=rfl
lemma d2{α}(f:α->α)(x:α):f^[3] x=f (f (f x)):=rfl
lemma dz{α}(f:α->α)(x:α):f^[4] x=f (f (f (f x))):=rfl
abbrev TW(n a m e:ℕ):=n+(m*(n+a)+e)
lemma cG{n a m e r j:ℕ}(c:r< m)(d:j< n+a):n+r*(n+a)+j< TW n a m e:=by unfold TW;have h:(r+1)*(n+a)<=m*(n+a):=eR (n+a) c;rw[eU,eV] at h;omega
def bW{n a m e:ℕ}(r:fj m)(j:fj (n+a)):fj (TW n a m e):=⟨n+r.val*(n+a)+j.val,cG r.isLt j.isLt⟩
def eW{n a m e:ℕ}(j:fj e):fj (TW n a m e):=⟨n+m*(n+a)+j.val,by unfold TW;omega⟩
def aF{n a m e:ℕ}(z:fe (TW n a m e))(r:fj m):fe (n+a):=λ j=>z (bW r j)
def bB{a m e:ℕ}(x:fd)(z:fe (TW x.length a m e)):Prop:=∀ j:fj x.length,z ⟨j.val,by unfold TW;omega⟩=if x[j.val] then 1 else 0
def bb{n a m e:ℕ}(z:fe (TW n a m e)):Prop:=∀ j:fj e,z (eW j)=0
noncomputable def av{a m e:ℕ}(x:fd)(ψs:fj m->Amp (x.length+a)):Amp (TW x.length a m e):=
 λ z=>by classical exact if bB x z/\bb z then ∏ r:fj m,ψs r (aF z r) else 0
def bc{a m e:ℕ}(x:fd)(c:0< x.length+a)(d:fj m->fe (x.length+a)):fe (TW x.length a m e):=λ u=>if h1:u.val< x.length then (if x[u.val] then 1 else 0) else if h2:u.val< x.length+m*(x.length+a) then d ⟨(u.val-x.length) / (x.length+a),(Nat.div_lt_iff_lt_mul c).mpr (by omega)⟩ ⟨(u.val-x.length) % (x.length+a),Nat.mod_lt _ c⟩ else 0
lemma bg{a m e:ℕ}(x:fd)(d:0< x.length+a)(g:fj m->fe (x.length+a))(r:fj m):aF (bc (e:=e) x d g) r=g r:=by
 funext j;unfold aF bc bW;have i:¬ (x.length+r.val*(x.length+a)+j.val< x.length):=(by omega);have k:x.length+r.val*(x.length+a)+j.val< x.length+m*(x.length+a):=by have h:(r.val+1)*(x.length+a)<=m*(x.length+a):=eR _ r.isLt;rw[eU,eV] at h;omega
 simp only[i,k,f9,f8];have c:x.length+r.val*(x.length+a)+j.val-x.length=j.val+r.val*(x.length+a):=(by omega);congr 1
 . exact f4 (by dsimp;rw[c,Nat.add_mul_div_right _ _ d,Nat.div_eq_of_lt j.isLt,Nat.zero_add])
 . exact f4 (by dsimp;rw[c,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt])
lemma cN{a m e:ℕ}(x:fd)(c:0< x.length+a)(d:fj m->fe (x.length+a)):bB x (bc (e:=e) x c d)/\bb (bc (e:=e) x c d):=
 ⟨λ j=>by unfold bc;simp[j.isLt],λ j=>by unfold bc;simp only[eW];have g:¬ (x.length+m*(x.length+a)+j.val< x.length):=(by omega);have h:¬ (x.length+m*(x.length+a)+j.val< x.length+m*(x.length+a)):=(by omega);simp[g,h]⟩
lemma cH{a m e:ℕ}(x:fd)(k:0< x.length+a){z:fe (TW x.length a m e)}(d:bB x z/\bb z):bc (e:=e) x k (aF z)=z:=by
 funext u;simp only[bc];by_cases h : u.val< x.length
 . simp only[h,f8];exact (d.1 ⟨u.val,h⟩).symm
 . simp only[h,f9];by_cases j : u.val< x.length+m*(x.length+a)
   . simp only[j,f8,aF,bW];congr 1;apply f4;dsimp;have:=Nat.div_add_mod (u.val-x.length) (x.length+a);rw[mul_comm] at this;omega
   . simp only[j,f9];have c:u.val-(x.length+m*(x.length+a))< e:=by have:=u.isLt;unfold TW at this;omega
     have g:eW (n:=x.length) (a:=a) (m:=m) (e:=e) ⟨u.val-(x.length+m*(x.length+a)),c⟩=u:=f4 (by simp[eW];omega);have i:=d.2 ⟨u.val-(x.length+m*(x.length+a)),c⟩;rw[g] at i;exact i.symm
lemma b9{W:ℕ}(c d:fi (fc W))(ψ:Amp W):runQ (c++d) ψ=runQ d (runQ c ψ):=by simp[runQ,List.foldl_append]
lemma du{W:ℕ}(c t:fj W)(y:fe W):(QGate.CNOT c t).mat.mulVec (ket y)=ket (if c=t\/y c=0 then y else V y t (1-y t)):=by
 classical funext z
 change ∑ x:fe W,controlled c t matX z x*ket y x=_;rw[sum_eq_single y]
 . simp only[ket,fa,mul_one,controlled,eB,V];by_cases k : c=t;· simp[k]
   by_cases i : y c=0
   . simp only[k,i,or_true,fa];by_cases d : z c=0;· simp[d]
     have w:z≠y:=λ h=>d (by rw[h,i]);have A:¬ ∀ j,j≠t->z j=y j:=λ h=>d (by rw[h c k,i]);simp[d,w,A]
   . have o:y c=1:=by generalize y c=v at i ⊢;fin_cases v<;>simp_all
     simp only[k,i,or_self,fb];by_cases d : z c=0
     . have p:z≠Function.update y t (1-y t):=λ h=>by
        have:=congrFun h c;simp[eG k,o,d] at this
       simp[d,show z≠y from λ h=>i (h ▸ d),p]
     . simp only[d,fb];by_cases g : ∀ j,j≠t->z j=y j
       . rw[cW g];have r:matX (z t) (y t)=if z t=1-y t then 1 else 0:=by
          generalize z t=u;generalize y t=v;fin_cases u<;>fin_cases v<;>rfl
         have B:(z=Function.update y t (1-y t))<->(z t=1-y t):=
          ⟨λ h=>by rw[h];simp,λ E=>funext λ j=>by
           by_cases s : j=t;· subst s;simpa using E
           . rw[eG s];exact g j s⟩
         rw[r];simp only[B]
       . rw[ce g,ce λ h=>g λ j s=>by rw[h,eG s]]
 . intro x _ C;simp[ket,C]
 . intro h;exact absurd (f3 y) h
def aV(n a m e r:ℕ)(hrm:r< m):(i:ℕ)->i<=n->fi (fc (TW n a m e))
 | 0,_=>[] | i+1,hi=>aV n a m e r hrm i (by omega)++[QGate.CNOT ⟨i,by unfold TW;omega⟩ ⟨n+r*(n+a)+i,cG hrm (by omega)⟩]
lemma cZ(n a m e r:ℕ)(c:r< m)(i:ℕ)(d:i<=n):(aV n a m e r c i d).length=i:=by
 induction i with | zero=>rfl | succ i ih=>simp[aV,ih (by omega)]
def aI(n a m e:ℕ):(k:ℕ)->k<=m->fi (fc (TW n a m e))
 | 0,_=>[] | k+1,hk=>aI n a m e k (by omega)++aV n a m e k (by omega) n f6
lemma bP(n a m e k:ℕ)(c:k<=m):(aI n a m e k c).length=k*n:=by
 induction k with | zero=>simp[aI] | succ k ih=>simp[aI,ih (by omega),cZ,eF]
lemma cO{x:fd}{a m e:ℕ}(r:ℕ)(p:r< m)(i:ℕ)(U:i<=x.length)(y:fe (TW x.length a m e))(L:bB x y)(g:∀ j (R:j< i),y ⟨x.length+r*(x.length+a)+j,cG p (by omega)⟩=0):runQ (aV x.length a m e r p i U) (ket y)=ket (λ u=>if h:x.length+r*(x.length+a)<=u.val/\u.val< x.length+r*(x.length+a)+i then initial x a ⟨u.val-(x.length+r*(x.length+a)),by omega⟩ else y u):=by
 let n:=x.length;let d:=n+r*(n+a);induction i with
 | zero=>simp only[aV,runQ,ey];congr 1;funext u;have s:¬ (d<=u.val/\u.val< d+0):=(by omega);simp[d,n,s]
 | succ i ih=>
  rw[aV,b9,ih (by omega) (λ j R=>g j (by omega))];simp only[runQ,ex,ey,du];congr 1;let c:fj (TW n a m e):=⟨i,by unfold TW;omega⟩;let t:fj (TW n a m e):=⟨d+i,cG p (by omega)⟩;have C:c≠t:=λ h=>by have:=f7 Fin.val h;dsimp[c,t,d] at this;omega
  let y':fe (TW n a m e):=λ u=>
   if h:d<=u.val/\u.val< d+i then initial x a ⟨u.val-d,by omega⟩ else y u
  change (if c=t\/y' c=0 then y' else V y' t (1-y' t))=_;have E:y' c=initial x a ⟨i,by omega⟩:=by have s:¬ (d<=c.val/\c.val< d+i):=(by dsimp[c,d];omega);dsimp[y'];rw[d5 s];have:=L ⟨i,by omega⟩;simp only[c,initial,show i< x.length by omega,f8];exact this
  have w:y' t=0:=by have s:¬ (d<=t.val/\t.val< d+i):=(by dsimp[t];omega);dsimp[y'];rw[d5 s];exact g i (by omega)
  funext u;by_cases o : u=t
  . subst o;have M:d<=t.val/\t.val< d+(i+1):=(by dsimp[t];omega);have F:(⟨t.val-d,by omega⟩:fj (n+a))=⟨i,by omega⟩:=f4 (by dsimp[t];omega);rw[dt M,F,<- E];by_cases A : y' c=0
    . rw[cW (Or.inr A),w,A]
    . rw[ce (λ h=>h.elim C A)];simp only[aK,fa,w];generalize y' c=v at A ⊢;fin_cases v<;>simp_all
  . have K:u.val≠d+i:=λ S=>o (f4 S);have z:(if c=t\/y' c=0 then y' else V y' t (1-y' t)) u=y' u:=by
     split_ifs<;>[rfl;simp[aK,o]]
    rw[z];dsimp[y'];have k:(d<=u.val/\u.val< d+(i+1))<->(d<=u.val/\u.val< d+i):=(by omega);by_cases B : d<=u.val/\u.val< d+i
    . rw[dt B,dt (k.mpr B)]
    . rw[d5 B,d5 (mt k.mp B)]
lemma dc{x:fd}{a m e:ℕ}(p:0< x.length+a):runQ (aI x.length a m e m f6) (ket (initial x (m*(x.length+a)+e)))=av (a:=a) (m:=m) (e:=e) x (λ _=>ket (initial x a)):=by
 let n:=x.length;let w:=n+a;have s:∀ k (K:k<=m),runQ (aI n a m e k K) (ket (initial x (m*w+e)))=ket (λ u=>if y:u.val< n then (if x[u.val] then 1 else 0) else if h2:u.val< n+k*w then initial x a ⟨(u.val-n) % w,Nat.mod_lt _ p⟩ else 0):=by
  intro k;induction k with
  | zero=>
   intro _;simp only[aI,runQ,ey];congr 1;funext u;by_cases h : u.val< n<;>simp[initial,h,n]
  | succ k ih=>
   intro K;rw[aI,b9,ih (by omega),cO k (by omega) n le_rfl]
   . congr 1;funext u;change (if h:n+k*w<=u.val/\u.val< n+k*w+n then initial x a ⟨u.val-(n+k*w),by omega⟩ else _)=_;by_cases E : u.val< n
     . have L:¬ (n+k*w<=u.val/\u.val< n+k*w+n):=(by omega);simp only[E,L,f8,f9]
     . by_cases y : n+k*w<=u.val/\u.val< n+k*w+n
       . have c:u.val< n+(k+1)*w:=(by rw[eU,eV];omega);simp only[E,y,c,f8,f9];exact f7 (initial x a) (f4 (by
          dsimp only;have A:u.val-n=(u.val-(n+k*w))+k*w:=(by omega);rw[A,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by have:n<=w:=(by dsimp[w];omega);omega)]))
       . simp only[E,y,f9];by_cases g : u.val< n+k*w
         . have c:u.val< n+(k+1)*w:=(by rw[eU,eV];omega);simp only[g,c,f8]
         . simp only[g,f9];by_cases c : u.val< n+(k+1)*w
           . simp only[c,f8];have A:u.val-n=(u.val-(n+k*w))+k*w:=(by omega);have t:u.val-(n+k*w)< w:=(by rw[eU,eV] at c;omega);have B:¬ (u.val-n) % w< n:=(by rw[A,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt t];omega);simp[initial,n,B]
           . simp only[c,f9]
   . intro j;simp[n,j.isLt]
   . intro j M;dsimp[n,w];split_ifs<;>first | omega | rfl
 rw[s m le_rfl];have C:(λ u:fj (TW n a m e)=>if y:u.val< n then (if x[u.val] then 1 else 0) else if h2:u.val< n+m*w then initial x a ⟨(u.val-n) % w,Nat.mod_lt _ p⟩ else 0)=bc (e:=e) x p (λ _=>initial x a):=rfl;rw[C];classical
 funext z;simp only[av,ket];by_cases i : bB x z/\bb z
 . simp only[i,and_self,fa];have o:(z=bc (e:=e) x p (λ _=>initial x a))<->(∀ r:fj m,aF z r=initial x a):=
    ⟨λ F r=>by rw[F,bg],λ d=>by rw[<- cH x p i];congr 1;funext r;exact d r⟩
   by_cases d : ∀ r:fj m,aF z r=initial x a
   . rw[cW (o.mpr d)];symm;exact prod_eq_one λ r _=>by rw[cW (d r)]
   . rw[ce (mt o.mp d)];have ⟨r,hr⟩:∃ r:fj m,aF z r≠initial x a:=(by by_contra h;push Not at h;exact d h);symm;exact prod_eq_zero (f3 r) (by rw[ce hr])
 . simp only[i,fb];rw[ce λ F=>i (by rw[F];exact cN x p _)]
def aH{w W:ℕ}(c:ℕ)(d:c+w<=W)(g:Nand w):Nand W:=⟨⟨c+g.a.val,by omega⟩,⟨c+g.b.val,by omega⟩,⟨c+g.dst.val,by omega⟩,λ h=>g.a_ne (f4 (by have:=f7 Fin.val h;dsimp at this;omega)),λ h=>g.b_ne (f4 (by have:=f7 Fin.val h;dsimp at this;omega))⟩
def ar{w W:ℕ}(off:ℕ)(hoff:off+w<=W):fc w->fc W
 | .rnand g=>.rnand (aH off hoff g) | .H q=>.H ⟨off+q.val,by omega⟩ | .T q=>.T ⟨off+q.val,by omega⟩ | .CNOT c t=>.CNOT ⟨off+c.val,by omega⟩ ⟨off+t.val,by omega⟩
def aJ(n a m e:ℕ)(c:fi (fc (n+a))):(k:ℕ)->k<=m->fi (fc (TW n a m e))
 | 0,_=>[]
 | k+1,hk=>aJ n a m e c k (by omega)++c.map (ar (n+k*(n+a)) (by
  unfold TW;have h:(k+1)*(n+a)<=m*(n+a):=eR _ hk;rw[eU,eV] at h;omega))
lemma bQ(n a m e:ℕ)(c:fi (fc (n+a)))(k:ℕ)(d:k<=m):(aJ n a m e c k d).length=k*c.length:=by
 induction k with | zero=>simp[aJ] | succ k ih=>simp[aJ,ih (by omega),eF]
def aR{n a m e:ℕ}(z:fe (TW n a m e))(c:fj m)(d:fe (n+a)):fe (TW n a m e):=λ u=>if h:n+c.val*(n+a)<=u.val/\u.val< n+(c.val+1)*(n+a) then d ⟨u.val-(n+c.val*(n+a)),by rw[eU,eV] at h;omega⟩ else z u
lemma bj{n a m e:ℕ}(z:fe (TW n a m e))(c:fj m)(d:fe (n+a)):aF (aR z c d) c=d:=by
 funext j;unfold aF aR;have h:n+c.val*(n+a)<=(bW (e:=e) c j).val/\(bW (e:=e) c j).val< n+(c.val+1)*(n+a):=(by simp only[bW,eU,eV];omega);simp only[h,f8];congr 1;exact f4 (by simp[bW])
lemma d0{n a m e:ℕ}(z:fe (TW n a m e)){c r:fj m}(d:r≠c)(i:fe (n+a)):aF (aR z c i) r=aF z r:=by
 funext j;unfold aF aR;have g:¬ (n+c.val*(n+a)<=(bW (e:=e) r j).val/\(bW (e:=e) r j).val< n+(c.val+1)*(n+a)):=by
  simp only[bW];intro ⟨h1,h2⟩;rcases lt_or_gt_of_ne (λ e'=>d (f4 e')) with hlt | hgt
  . have h:(r.val+1)*(n+a)<=c.val*(n+a):=eR _ hlt;rw[eU,eV] at h;omega
  . have h:(c.val+1)*(n+a)<=r.val*(n+a):=eR _ hgt;omega
 simp[g]
lemma d6{a m e:ℕ}(x:fd)(z:fe (TW x.length a m e))(c:fj m)(d:fe (x.length+a)):(bB x (aR z c d)/\bb (aR z c d))<->(bB x z/\bb z):=by
 have i:bB x (aR z c d)<->bB x z:=forall_congr' λ j=>by unfold aR;have g:¬ (x.length+c.val*(x.length+a)<=j.val/\j.val< x.length+(c.val+1)*(x.length+a)):=(by omega);simp[g]
 have k:bb (aR z c d)<->bb z:=forall_congr' λ j=>by
  unfold aR;have g:¬ (x.length+c.val*(x.length+a)<=(eW (n:=x.length) (a:=a) (m:=m) j).val/\ (eW (n:=x.length) (a:=a) (m:=m) j).val< x.length+(c.val+1)*(x.length+a)):=by simp only[eW];have h:(c.val+1)*(x.length+a)<=m*(x.length+a):=eR _ c.isLt;omega
  simp[g]
 exact and_congr i k
lemma bC{n a m e:ℕ}(c:fj m)(u:fj (TW n a m e)):(n+c.val*(n+a)<=u.val/\u.val< n+(c.val+1)*(n+a))<->∃ j:fj (n+a),u=bW c j:=⟨λ d=>⟨⟨u.val-(n+c.val*(n+a)),by rw[eU,eV] at d;omega⟩,f4 (by simp only[bW];omega)⟩,
  λ ⟨j,hj⟩=>by rw[hj];simp only[bW,eU,eV];omega⟩
abbrev bG{n a m e:ℕ}(r0_:fj m)(z y:fe (TW n a m e)):Prop:=∀ u,¬ (n+r0_.val*(n+a)<=u.val/\u.val< n+(r0_.val+1)*(n+a))->z u=y u
lemma cf{n a m e:ℕ}(c:fj m)(o:n+c.val*(n+a)+(n+a)<=TW n a m e)(q:fj (n+a))(z y:fe (TW n a m e))(g:bG c z y):(∀ u,u≠⟨n+c.val*(n+a)+q.val,by omega⟩->z u=y u)<->(∀ j:fj (n+a),j≠q->aF z c j=aF y c j):=⟨λ h j i=>h (bW c j) λ k=>i (f4 (by have:=f7 Fin.val k;simp only[bW] at this;omega)),
  λ h u p=>by
   by_cases d : n+c.val*(n+a)<=u.val/\u.val< n+(c.val+1)*(n+a)
   . rcases (bC c u).mp d with ⟨j,rfl⟩;exact h j λ i=>p (by subst i;rfl)
   . exact g u d⟩
lemma cn{n a m e:ℕ}(c:fj m)(g:n+c.val*(n+a)+(n+a)<=TW n a m e)(q:fj (n+a))(U:Matrix (fj 2) (fj 2) ℂ)(z y:fe (TW n a m e)):onQubit ⟨n+c.val*(n+a)+q.val,by omega⟩ U z y=if bG c z y then onQubit q U (aF z c) (aF y c) else 0:=by
 simp only[onQubit,eB];by_cases d : bG c z y
 . rw[cW d];simp only[cf c g q z y d];rfl
 . have i:¬ ∀ u,u≠⟨n+c.val*(n+a)+q.val,by omega⟩->z u=y u:=λ h=>d λ u k=>
    h u λ j=>k (by rw[j];simp only[eU,eV];omega)
   rw[ce d,ce i]
lemma cg{n a m e:ℕ}(d:fj m)(o:n+d.val*(n+a)+(n+a)<=TW n a m e)(g:fc (n+a))(z y:fe (TW n a m e)):(ar (n+d.val*(n+a)) o g).mat z y=if bG d z y then g.mat (aF z d) (aF y d) else 0:=by
 let k:=n+d.val*(n+a);cases g with
 | H q=>exact cn d o q matH z y | T q=>exact cn d o q matT z y
 | CNOT c t=>
  simp only[ar,QGate.mat,Gate.mat,controlled,eB];have B:(⟨k+c.val,by omega⟩:fj (TW n a m e))=⟨k+t.val,by omega⟩<->c=t:=
   ⟨λ h=>f4 (by have:=f7 Fin.val h;dsimp at this;omega),λ h=>by subst h;rfl⟩
  by_cases i : bG d z y
  . have C:(z=y)<->(aF z d=aF y d):=
     ⟨λ h=>by subst h;rfl,λ x=>funext λ u=>by
      by_cases h : k<=u.val/\u.val< n+(d.val+1)*(n+a)
      . rcases (bC d u).mp h with ⟨j,rfl⟩;exact congrFun x j
      . exact i u h⟩
    conv_rhs=>rw[cW i]
    dsimp[k] at B;simp only[B,C,cf d o t z y i];rfl
  . have p:z≠y:=λ h=>i λ u _=>congrFun h u;have E:¬ ∀ u,u≠⟨k+t.val,by omega⟩->z u=y u:=λ h=>i λ u F=>
     h u λ r=>F (by rw[r];simp only[k,eU,eV];omega)
    conv_rhs=>rw[ce i]
    simp only[p,E,fb];split_ifs<;>rfl
 | rnand g=>
  simp only[ar,QGate.mat,eB,ket,Nand.perm];change (if z=(aH k o g).toggle y then (1:ℂ) else 0)=if bG d z y then (if aF z d=g.toggle (aF y d) then 1 else 0) else 0;have s:(z=(aH k o g).toggle y)<->(bG d z y/\aF z d=g.toggle (aF y d)):=by
   constructor
   . intro h;subst h;refine ⟨λ u F=>by
      have p:u≠(aH k o g).dst:=λ r=>F (by rw[r];simp only[aH,k,eU,eV];omega);simp[Nand.toggle,eG p],funext λ j=>by
      by_cases A : j=g.dst
      . subst A;simp[aF,Nand.toggle,Nand.value,aH,bW,k]
      . have p:bW (e:=e) d j≠(aH k o g).dst:=λ r=>
         A (f4 (by have:=f7 Fin.val r;simp only[bW,aH,k] at this;omega))
        simp[aF,Nand.toggle,eG A,eG p]⟩
   . rintro ⟨i,x⟩;funext u;by_cases h : k<=u.val/\u.val< n+(d.val+1)*(n+a)
     . rcases (bC d u).mp h with ⟨j,rfl⟩;have A:=congrFun x j
       by_cases w : j=g.dst
       . subst w;simpa[aF,Nand.toggle,Nand.value,aH,bW,k] using A
       . have p:bW (e:=e) d j≠(aH k o g).dst:=λ r=>
          w (f4 (by have:=f7 Fin.val r;simp only[bW,aH,k] at this;omega))
         simpa[aF,Nand.toggle,eG w,eG p] using A
     . have p:u≠(aH k o g).dst:=λ r=>h (by rw[r];simp only[aH,k,eU,eV];omega);rw[i u h];simp[Nand.toggle,eG p]
  by_cases i : bG d z y
  . conv_rhs=>rw[cW i]
    exact if_congr (s.trans (and_iff_right i)) rfl rfl
  . conv_rhs=>rw[ce i]
    rw[ce (λ h=>i (s.mp h).1)]
lemma bL{a m e:ℕ}(x:fd)(c:fj m)(d:x.length+c.val*(x.length+a)+(x.length+a)<=TW x.length a m e)(g:fc (x.length+a))(ψs:fj m->Amp (x.length+a)):(ar (x.length+c.val*(x.length+a)) d g).mat.mulVec (av (e:=e) x ψs)=av (e:=e) x (V ψs c (g.mat.mulVec (ψs c))):=by
 classical funext z
 change ∑ y,(ar (x.length+c.val*(x.length+a)) d g).mat z y*av (e:=e) x ψs y=_;have o:∑ y,(ar (x.length+c.val*(x.length+a)) d g).mat z y*av (e:=e) x ψs y=∑ y ∈ univ.image (aR z c),(ar (x.length+c.val*(x.length+a)) d g).mat z y*av (e:=e) x ψs y:=by
  symm;apply sum_subset (subset_univ _);intro y _ A;rw[cg c d g z y];have p:¬ bG c z y:=λ s=>
   A (mem_image.mpr ⟨aF y c,f3 _,funext λ u=>by
    simp only[aR];split_ifs with hin
    . simp only[aF,bW];congr 1;exact f4 (by dsimp;omega)
    . exact s u hin⟩)
  rw[ce p,zero_mul]
 rw[o,sum_image]
 . have j:∀ i,(ar (x.length+c.val*(x.length+a)) d g).mat z (aR z c i)=g.mat (aF z c) i:=λ i=>by
    rw[cg c d g z (aR z c i),bj,cW λ u E=>by unfold aR;rw[d5 E]]
   simp_rw[j];by_cases t : bB x z/\bb z
   . simp only[av,d6,t,and_self,fa];have k:∀ i,∏ r:fj m,ψs r (aF (aR z c i) r)=ψs c i*∏ r ∈ univ.erase c,ψs r (aF z r):=λ i=>by
      rw[<- mul_prod_erase univ _ (mem_univ c),bj];exact f7 _ (prod_congr rfl λ r w=>by rw[d0 z (ne_of_mem_erase w)])
     simp_rw[k,<- mul_assoc,<- sum_mul];rw[<- mul_prod_erase univ _ (mem_univ c),V,eJ];exact f7 _ (prod_congr rfl λ r w=>by rw[eG (ne_of_mem_erase w)])
   . rw[sum_eq_zero λ i _=>mul_eq_zero_of_right _ (by simp only[av,d6,t,fb])];simp only[av,t,fb]
 . intro B _ C _ h;simpa[bj] using f7 (aF · c) h
lemma bM{a m e:ℕ}(x:fd)(i:fi (fc (x.length+a)))(ψ₀:Amp (x.length+a)):runQ (aJ x.length a m e i m f6) (av (e:=e) x (λ _=>ψ₀))=av (e:=e) x (λ _=>runQ i ψ₀):=by
 have j:∀(c:fj m) (d:x.length+c.val*(x.length+a)+(x.length+a)<=TW x.length a m e) (i:fi (fc (x.length+a))) (ψs:fj m->Amp (x.length+a)),runQ (i.map (ar (x.length+c.val*(x.length+a)) d)) (av (e:=e) x ψs)=av (e:=e) x (V ψs c (runQ i (ψs c))):=by
  intro c d i;induction i with
  | nil=>intro ψs;simp[runQ,V] | cons g i ih=>intro ψs;simp only[List.map_cons,runQ,ex];rw[bL x c d g ψs];change runQ (i.map (ar (x.length+c.val*(x.length+a)) d)) _=_;rw[ih];simp[V,eI,runQ]
 have o:∀ k (p:k<=m),runQ (aJ x.length a m e i k p) (av (e:=e) x (λ _=>ψ₀))=av (e:=e) x (λ r=>if r.val< k then runQ i ψ₀ else ψ₀):=by
  intro k;induction k with
  | zero=>intro _;simp[aJ,runQ]
  | succ k ih=>
   intro p;rw[aJ,b9,ih (by omega),j ⟨k,p⟩ _ i];congr 1;funext r;by_cases s : r=⟨k,p⟩
   . subst s;simp[V]
   . have:r.val≠k:=λ h=>s (f4 h);simp[V,eG s,show r.val< k+1<->r.val< k by omega]
 rw[o m le_rfl];congr 1;funext r;simp[r.isLt]
def cI{W:ℕ}(a b d:ℕ)(c:a< W)(g:b< W)(i:d< W)(j:a≠d)(k:b≠d):Nand W:=⟨⟨a,c⟩,⟨b,g⟩,⟨d,i⟩,λ h=>j (f7 Fin.val h),λ h=>k (f7 Fin.val h)⟩
def bk(n a m:ℕ)(q:fj (n+a))(r:ℕ)(c:r< m):fi (Nand (TW n a m (3*m+1))):=
 let M:=n+m*(n+a);have d:n+r*(n+a)+q.val< M:=by have h:(r+1)*(n+a)<=m*(n+a):=eR _ c;rw[eU,eV] at h;have:=q.isLt;dsimp[M];omega
 [cI (M+3*r) (M+3*r) (M+3*r+1) (by unfold TW;omega) (by unfold TW;omega) (by unfold TW;omega) (by omega) (by omega),cI (n+r*(n+a)+q.val) (n+r*(n+a)+q.val) (M+3*r+2) (by unfold TW;omega) (by unfold TW;omega) (by unfold TW;omega) (by omega) (by omega),cI (M+3*r+1) (M+3*r+2) (M+3*r+3) (by unfold TW;omega) (by unfold TW;omega) (by unfold TW;omega) (by omega) (by omega)]
def aC(n a m:ℕ)(q:fj (n+a)):(j:ℕ)->j<=m->fi (Nand (TW n a m (3*m+1)))
 | 0,_=>[] | j+1,hj=>aC n a m q j (by omega)++bk n a m q j (by omega)
def bJ(n a m:ℕ)(q:fj (n+a)):=aC n a m q m f6
lemma bU(n a m:ℕ)(q:fj (n+a))(j:ℕ)(c:j<=m):(aC n a m q j c).length=3*j:=by
 induction j with | zero=>rfl | succ j ih=>simp[aC,bk,ih (by omega)];omega
lemma bV(n a m:ℕ)(q:fj (n+a))(j:ℕ)(d:j<=m):∀ g ∈ aC n a m q j d,n+m*(n+a)+1<=g.dst.val/\g.dst.val<=n+m*(n+a)+3*j:=by
 induction j with
 | zero=>intro _ c;cases c
 | succ j ih=>
  intro g c;rcases List.mem_append.mp c with h1 | h2
  . have:=ih (by omega) g h1;omega
  . simp only[bk,cI,ez,eA,or_false] at h2;rcases h2 with rfl|rfl | rfl<;>dsimp<;>omega
lemma d1(n a m:ℕ)(q:fj (n+a))(j:ℕ)(p:j<=m):(aC n a m q j p).Pairwise (λ g h=>g.dst≠h.dst):=by
 induction j with
 | zero=>exact List.Pairwise.nil
 | succ j ih=>
  rw[aC,List.pairwise_append];refine ⟨ih (by omega),?_,?_⟩
  . simp only[bk,cI,List.pairwise_cons,ez,eA,or_false,List.Pairwise.nil,and_true];refine ⟨λ h d=>?_,λ h d=>?_,λ _ h=>h.elim⟩
    . rcases d with rfl|rfl<;>intro c<;>have:=f7 Fin.val c<;>dsimp at this<;>omega
    . subst d;intro c;have:=f7 Fin.val c;dsimp at this;omega
  . intro g o h d c;have i:=(bV n a m q j (by omega) g o).2;simp only[bk,cI,ez,eA,or_false] at d;have k:=f7 Fin.val c;rcases d with rfl|rfl | rfl<;>dsimp at k<;>omega
lemma co(n a m:ℕ)(q:fj (n+a))(z:fe (TW n a m (3*m+1)))(w:bb z):∀ j (s:j<=m),(∀ u,u.val< n+m*(n+a)->runNand (aC n a m q j s) z u=z u)/\ (runNand (aC n a m q j s) z ⟨n+m*(n+a)+3*j,by unfold TW;omega⟩=0<->∀ r:fj m,r.val< j->z (bW r q)=0):=by
 have c:∀ {W} {u v:fj W},u.val≠v.val->u≠v:=λ h A=>h (f7 Fin.val A);intro j;induction j with
 | zero=>
  intro _;refine ⟨λ _ _=>rfl,?_⟩
  have x:z ⟨n+m*(n+a),by unfold TW;omega⟩=0:=(by simpa[eW] using w ⟨0,by omega⟩);simp[runNand,aC,x]
 | succ j ih=>
  intro s;rcases ih (by omega) with ⟨g,p⟩
  let t:=runNand (aC n a m q j (by omega)) z;have d:runNand (aC n a m q (j+1) s) z=runNand (bk n a m q j (by omega)) t:=(by simp[aC,runNand,List.foldl_append,t]);have k:n+j*(n+a)+q.val< n+m*(n+a):=by have h:(j+1)*(n+a)<=m*(n+a):=eR _ s;rw[eU,eV] at h;have:=q.isLt;omega
  constructor
  . intro u y;rw[d];simp only[bk,cI,runNand,ex,ey,Nand.write];rw[eG (c (by dsimp;omega)),eG (c (by dsimp;omega)),eG (c (by dsimp;omega))];exact g u y
  . rw[d];simp only[bk,cI,runNand,ex,ey,Nand.write,Nand.value];rw[<- show (⟨n+m*(n+a)+3*j+3,by unfold TW;omega⟩:fj (TW n a m (3*m+1)))=⟨n+m*(n+a)+3*(j+1),by unfold TW;omega⟩ from Fin.ext (by dsimp;omega),eJ,eG (c (by dsimp;omega)),eJ,eJ,eG (c (by dsimp;omega))];dsimp[t];rw[g ⟨n+j*(n+a)+q.val,by unfold TW;omega⟩ k];have o:∀ u v:fj 2,1-(1-u*u)*(1-v*v)=0<->u=0/\v=0:=(by decide);rw[o,p];exact ⟨λ ⟨hp,hn⟩ r B=>if hrj:r.val=j then by rw[show r=⟨j,by omega⟩ from Fin.ext hrj];exact hn else hp r (by omega),λ i=>⟨λ r B=>i r (by omega),i ⟨j,by omega⟩ (eO j)⟩⟩
def b7{W:ℕ}:fi (Nand W)->Equiv.Perm (fe W)
 | []=>Equiv.refl _ | g::gs=>g.perm.trans (b7 gs)
lemma cC{W:ℕ}(c:fi (Nand W))(v:Amp W)(y:fe W):runQ (c.map QGate.rnand) v y=v ((b7 c).symm y):=by
 induction c generalizing v y with
 | nil=>rfl
 | cons g c ih=>
  change runQ (c.map QGate.rnand) ((QGate.rnand g).mat.mulVec v) y=_;rw[ih];simp only[b7,Equiv.symm_trans_apply];let z:=(b7 c).symm y;change ∑ x:fe W,ket (g.perm x) z*v x=v (g.perm.symm z);rw[sum_eq_single (g.perm.symm z)]
  . simp[ket]
  . intro x _ d;simp[ket,show z≠g.perm x from λ h=>d (by rw[h,Equiv.symm_apply_apply])]
  . intro h;exact absurd (f3 _) h
lemma ck{W:ℕ}(d:fi (Nand W))(z:fe W)(c:∀ g ∈ d,z g.dst=0)(i:d.Pairwise (λ g h=>g.dst≠h.dst)):b7 d z=runNand d z:=by
 induction d generalizing z with
 | nil=>rfl | cons g d ih=>obtain ⟨o,p⟩:=List.pairwise_cons.mp i;simp only[b7,Equiv.trans_apply,runNand,ex];have k:g.perm z=g.write z:=g.toggle_eq_write z (c g List.mem_cons_self);rw[k];exact ih _ (λ h j=>by simp[Nand.write,(o h j).symm,c h (List.mem_cons_of_mem _ j)]) p
lemma cp{a m:ℕ}(x:fd)(q:fj (x.length+a))(ψ:Amp (x.length+a))(s:∑ y:fe (x.length+a),normSq (ψ y)=1):probOne ⟨x.length+m*(x.length+a)+3*m,by unfold TW;omega⟩ (runQ ((bJ x.length a m q).map QGate.rnand) (av (e:=3*m+1) x (λ _=>ψ)))=1-(1-probOne q ψ)^m:=by
 classical
 let n:=x.length;have B:0< n+a:=Nat.pos_of_ne_zero λ h=>by have:=q.isLt;omega
 let W:=TW n a m (3*m+1);let w:=bc (m:=m) (e:=3*m+1) x B;let c:=bJ n a m q;let d:fj W:=⟨n+m*(n+a)+3*m,by unfold W TW;omega⟩;let φ:=runQ (c.map QGate.rnand) (av (e:=3*m+1) x (λ _=>ψ));have i:∀(f:fe W->ℝ),(∀ z,¬ (bB x z/\bb z)->f z=0)->∑ z,f z=∑ k:fj m->fe (n+a),f (w k):=by
  intro f S;have M:∑ z,f z=∑ z ∈ univ.image w,f z:=by
   symm;apply sum_subset (subset_univ _);intro z _ E;by_cases p : bB x z/\bb z
   . exact absurd (mem_image.mpr ⟨aF z,f3 _,cH x B p⟩) E
   . exact S z p
  rw[M,sum_image];intro U _ h0 _ h;funext r;simpa[w,bg] using f7 (aF · r) h
 have j:∑ z:fe W,normSq (av (m:=m) (e:=3*m+1) x (λ _=>ψ) z)=1:=(by rw[i _ (λ z E=>by simp[av,E])];simp_rw[w,av,cN,and_self,fa,bg,map_prod];rw[(Fintype.prod_sum (λ (_:fj m) (y:fe (n+a))=>normSq (ψ y))).symm];simp[n,s]);have F:probOne d φ+∑ y,(if y d=0 then normSq (φ y) else 0)=1:=by
  rw[<- show ∑ y,normSq (φ y)=1 by rw[runQ_mass,j],probOne,<- sum_add_distrib];exact sum_congr rfl λ y _=>by generalize y d=b;fin_cases b<;>simp
 have K:∑ y,(if y d=0 then normSq (φ y) else 0)=(1-probOne q ψ)^m:=by
  simp_rw[φ,cC];rw[<- Equiv.sum_comp (b7 c)];simp only[Equiv.symm_apply_apply];rw[i _ (λ z E=>by simp[av,E])];have A:∀ k:fj m->fe (n+a),(if b7 c (w k) d=0 then normSq (av (e:=3*m+1) x (λ _=>ψ) (w k)) else 0)=∏ r:fj m,(if k r q=0 then normSq (ψ (k r)) else 0):=by
   intro k;have p:=cN (e:=3*m+1) x B k;have t:∀ g ∈ c,w k g.dst=0:=λ g hg=>by
    have R:=p.2 ⟨g.dst.val-(n+m*(n+a)),by have:=g.dst.isLt;unfold TW at this;omega⟩
    rwa[show eW (n:=n) (a:=a) (m:=m) (e:=3*m+1) ⟨g.dst.val-(n+m*(n+a)),_⟩=g.dst from Fin.ext (by have:=(bV n a m q m le_rfl g hg).1;simp[eW];omega)] at R
   rw[ck c _ t (d1 n a m q m le_rfl)];have C:(runNand c (bc (m:=m) (e:=3*m+1) x B k) d=0)<->(∀ r:fj m,k r q=0):=(by dsimp[c,d,bJ];rw[(co n a m q _ p.2 m le_rfl).2];exact ⟨λ h r=>(congrFun (bg x B k r) q).symm.trans (h r r.isLt),λ h r _=>(congrFun (bg x B k r) q).trans (h r)⟩);simp only[w,av,p,and_self,fa,bg,map_prod];by_cases o : ∀ r:fj m,k r q=0
   . simp only[C.mpr o,fa];exact (prod_congr rfl λ r _=>by simp[o r]).symm
   . simp only[mt C.mp o,fb];have ⟨r,hr⟩:∃ r:fj m,k r q≠0:=(by by_contra h;push Not at h;exact o h);exact (prod_eq_zero (f3 r) (by simp[hr])).symm
  simp_rw[A];rw[(Fintype.prod_sum (λ (_:fj m) (y:fe (n+a))=>if y q=0 then normSq (ψ y) else 0)).symm];have L:∑ y:fe (n+a),(if y q=0 then normSq (ψ y) else 0)=1-probOne q ψ:=by
   have:(∑ y:fe (n+a),if y q=0 then normSq (ψ y) else 0)+probOne q ψ=1:=by
    rw[<- s,probOne,<- sum_add_distrib];exact sum_congr rfl λ y _=>by generalize y q=b;fin_cases b<;>simp
   linarith
  simp[L]
 linarith
def be(c k n:ℕ):ℕ:=(n+2*c+1)^(k+1)
def b8(F:∀ n,Program fc n)(c k n:ℕ):Program fc n:=
 let C:=F n;let m:=be c k n
 {ancillas:=m*(n+C.ancillas)+(3*m+1)
  output:=⟨n+m*(n+C.ancillas)+3*m,by omega⟩
  gates:=aI n C.ancillas m (3*m+1) m f6++aJ n C.ancillas m (3*m+1) C.gates m f6++(bJ n C.ancillas m C.output).map QGate.rnand}
lemma cq(F:∀ n,Program fc n)(c k:ℕ)(x:fd):acceptance (b8 F c k) x=1-(1-acceptance F x)^be c k x.length:=by
 let C:=F x.length;have g:0< x.length+C.ancillas:=Nat.pos_of_ne_zero λ h=>by have:=C.output.isLt;omega
 have d:∑ y:fe (x.length+C.ancillas),normSq (runQ C.gates (ket (initial x C.ancillas)) y)=1:=by
  rw[runQ_mass];classical simp[ket,apply_ite normSq]
 unfold acceptance;dsimp[b8];rw[b9,b9,dc g,bM];exact cp x C.output _ d
lemma bX(p:ℝ)(g:0<=p)(h:p<=1):∀ r:ℕ,(1-p)^r*(1+(r:ℝ)*p)<=1
 | 0=>by simp
 | r+1=>by
  have ih:=bX p g h r;have c:(1-p)*(1+((r+1:ℕ):ℝ)*p)<=1+(r:ℝ)*p:=by
   push_cast;nlinarith [mul_nonneg (sq_nonneg p) (show (0:ℝ)<=(r:ℝ)+1 by positivity)]
  have d:0<=(1-p)^r:=pow_nonneg (by linarith) r;exact f5 (by convert mul_le_mul_of_nonneg_left c d using 1;ring) ih
lemma dv(L:DecisionLanguage)(F:∀ n,Program fc n)(c k:ℕ)(d:∀ x:fd,(x ∈ L->(1:ℝ)<=↑(c*(x.length+1)^k)*acceptance F x)/\ (x ∉ L->acceptance F x=0))(x:fd):(x ∈ L->(2:ℝ) / 3<=acceptance (b8 F c k) x)/\(x ∉ L->acceptance (b8 F c k) x<=(1:ℝ) / 3):=by
 rw[cq];have ⟨hp0,hp1⟩:=acceptance_mem_unitInterval F x;refine ⟨λ h=>?_,λ h=>by rw[(d x).2 h];simp only[sub_zero,one_pow,sub_self];norm_num⟩
 have i:=(d x).1 h;have g:2*c*(x.length+1)^k<=be c k x.length:=(by unfold be;rw[pow_succ'];exact Nat.mul_le_mul (by omega) (f0 (by omega) k));have hm_ge':(2*c*(x.length+1)^k:ℝ)<=(be c k x.length:ℝ):=(by exact_mod_cast g);have j:(2:ℝ)<=(be c k x.length:ℝ)*acceptance F x:=by
  push_cast at i ⊢;nlinarith [mul_le_mul_of_nonneg_right hm_ge' hp0]
 have o:(1-acceptance F x)^be c k x.length*3<=1:=f5 (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)) (bX _ hp0 hp1 _);linarith
lemma dw(F:∀ n,Program fc n)(r:PolySize F)(c k:ℕ):PolySize (b8 F c k):=by
 rcases r with ⟨j,h,i⟩
 refine ⟨(2*c+1)^(k+1)*(3*j+8),k+1+h,λ n=>?_⟩
 let m:=be c k n;have o:1<=m:=eC _ _ (by omega);have s:=i n;simp only[b8,et,List.length_map,bP,bQ,bJ,bU];have g:n+(m*(n+(F n).ancillas)+(3*m+1))+(m*n+m*(F n).gates.length+3*m)<=m*(3*(n+(F n).ancillas+(F n).gates.length)+8):=(by nlinarith);have d:m<=(2*c+1)^(k+1)*(n+1)^(k+1):=(by unfold m be;rw[<- eE];exact f0 (by nlinarith) _);have p:3*(n+(F n).ancillas+(F n).gates.length)+8<=(3*j+8)*(n+1)^h:=by have:=eC h (n+1) (eQ n);nlinarith
 exact f5 g (f5 (Nat.mul_le_mul d p) (by rw[Nat.pow_add];ring_nf;exact f6))
abbrev OB:=Option ff
abbrev LB:=ListBlank OB
abbrev G(l:fi OB):LB:=ListBlank.mk l
abbrev ac(l:fi OB)(R:LB):LB:=append l R
def aU{Γ Λ:Type*}[fh Γ][fh Λ](M:ek Γ Λ)(o:Option (Cfg Γ Λ)):=o.bind (step M)
def an{Γ Λ:Type*}[fh Γ][fh Λ](M:ek Γ Λ)(c1_ c:Cfg Γ Λ)(t:ℕ):Prop:=∃ k ≤ t,(aU M)^[k] (D c1_)=D c
lemma an.refl{Γ Λ:Type*}[fh Γ][fh Λ](M:ek Γ Λ)(c):an M c c 0:=⟨0,f6,rfl⟩
lemma an.step{Γ Λ:Type*}[fh Γ][fh Λ]{M:ek Γ Λ}{c1_ c2_}(h:step M c1_=D c2_):an M c1_ c2_ 1:=⟨1,f6,by simpa[aU] using h⟩
lemma an.trans{Γ Λ:Type*}[fh Γ][fh Λ]{M:ek Γ Λ}{c1_ c2_ c3_ t1 t2}(g:an M c1_ c2_ t1)(h:an M c2_ c3_ t2):an M c1_ c3_ (t1+t2):=by
 rcases g with ⟨i,j,c⟩;rcases h with ⟨k,o,d⟩
 exact ⟨k+i,by omega,by rw[Function.iterate_add_apply,c,d]⟩
lemma an.mono{Γ Λ:Type*}[fh Γ][fh Λ]{M:ek Γ Λ}{c1_ c2_ t1 t2}(h:an M c1_ c2_ t1)(c:t1<=t2):an M c1_ c2_ t2:=by
 rcases h with ⟨k,d,e⟩;exact ⟨k,f5 d c,e⟩
lemma c6{Γ Λ:Type*}[fh Γ][fh Λ]{M:ek Γ Λ}{c1_ c2_ c3_ t}(c:an M c2_ c3_ t)(d:step M c1_=D c2_):an M c1_ c3_ (t+1):=((an.step d).trans c).mono (by omega)
lemma b6{Γ:Type*}[fh Γ](c:fi Γ)(a:Γ)(R:ListBlank Γ):append (c++[a]) R=append c (R.cons a):=by
 induction c with | nil=>rfl | cons x c ih=>simp[append,ih]
lemma cX{Γ:Type*}[fh Γ](c:fi Γ)(m:ℕ):ListBlank.mk (c++replicate m default)=ListBlank.mk c:=(Quotient.sound' (Or.inl ⟨m,rfl⟩)).symm
@[simp] lemma dG:(default:OB)=dW:=rfl
@[simp] lemma cJ:G [dW]=G []:=(Quotient.sound' (Or.inl ⟨1,rfl⟩)).symm
@[simp] lemma dE:ListBlank.cons (dW:OB) (G [])=G []:=cJ
@[simp] lemma dK(l:fi OB):ListBlank.mk (l.headI::l.tail)=G l:=by
 cases l with | nil=>exact cJ | cons _ _=>rfl
lemma dl{Γ Λ:Type*}[fh Γ][fh Λ](M:ek Γ Λ)(q:Λ)(p:Γ->ff)(h:∀ a,p a=N->M q a=D (q,.move .right)):∀(c:fi Γ),(∀ y ∈ c,p y=N)->∀ L R,(aU M)^[c.length] (D ⟨q,mk' L (append c R)⟩)=D ⟨q,mk' (append (Y c) L) R⟩:=by
 intro c;induction c with
 | nil=>intro _ _ _;rfl
 | cons y c ih=>
  intro d L R;rw[es,eK,show aU M (D ⟨q,mk' L (append (y::c) R)⟩)=D ⟨q,mk' (L.cons y) (append c R)⟩ by simp[aU,step,append,h y (d y List.mem_cons_self)]]
  simpa[b6] using ih (λ x g=>d x (List.mem_cons_of_mem _ g)) (L.cons y) R
lemma dx{Γ Λ:Type*}[fh Γ][fh Λ](M:ek Γ Λ)(q:Λ)(p:Γ->ff)(i:∀ a,p a=N->M q a=D (q,.move .left)):∀(c:fi Γ),(∀ y ∈ c,p y=N)->∀ L R,(aU M)^[c.length] (D ⟨q,(mk' (append (Y c) L) R).move .left⟩)=D ⟨q,(mk' L (append c R)).move .left⟩:=by
 intro c;refine reverseRecOn c (λ _ _ _=>rfl) λ ys' y ih d L R=>?_
 have g:(mk' (append (Y (ys'++[y])) L) R).move .left=mk' (append (Y ys') L) (R.cons y):=by simp[append]
 rw[et,List.length_singleton,eK,g,show aU M (D ⟨q,mk' (append (Y ys') L) (R.cons y)⟩)=D ⟨q,(mk' (append (Y ys') L) (R.cons y)).move .left⟩ by simp[aU,step,i y (d y (by simp))]]
 simpa[b6] using ih (λ x h=>d x (by simp[h])) L (R.cons y)
lemma cP{d:fi OB}{c:fd}(h:G d=G (c.map D)):∃ m,d=c.map D++replicate m dW:=by
 rcases Quotient.exact' h with ⟨m,g⟩ | ⟨m,g⟩
 . cases m with
   | zero=>exact ⟨0,by simpa using g.symm⟩
   | succ m=>
    exfalso;have i:(c.map D).length=d.length+(m+1):=by rw[g];simp
    have j:(c.map D)[d.length+m]'(by omega)=(d++replicate (m+1) dW)[d.length+m]'(by simp):=(by congr 1);rw[List.getElem_append_right (by omega),List.getElem_replicate] at j;simp at j
 . exact ⟨m,g⟩
lemma bR{ι:Type}{d t:ι->fd}{Λ:Type}[Fintype Λ][fh Λ](M:ek OB Λ)(c k:ℕ)(w:∀ i,∃ z,an M (init ((d i).map D)) z (c*((d i).length+1)^k)/\ step M z=dW/\z.Tape.right₀=G ((t i).map D)):PolyTransduces d t:=by
 classical
 have C:0< Fintype.card Λ:=Fintype.card_pos_iff.mpr ⟨default⟩;let s:=Fintype.card Λ - 1;have j:Fintype.card Λ=s+1:=(by omega);let E:=(Fintype.equivFin Λ).trans (finCongr j);let e:=E.trans (Equiv.swap (E default) 0);have x:e default=0:=(by simp[e]);let M':Machine s:=λ q a=>(M (e.symm q) a).map λ (q',act)=>(e q',act);let g:Cfg OB Λ->Cfg OB (fj (s+1)):=λ c=>⟨e c.q,c.Tape⟩;have h:∀ aD,step M' (g aD)=(step M aD).map g:=λ aD=>by
  simp only[step,M',g,Equiv.symm_apply_apply];cases M aD.q aD.Tape.head<;>rfl
 have p:∀ m o,(aU M')^[m] (o.map g)=((aU M)^[m] o).map g:=by
  intro m;induction m with
  | zero=>intro _;rfl
  | succ m ih=>intro o;rw[eK,eK,show aU M' (o.map g)=(aU M o).map g by cases o with | none=>rfl | some c=>simp[aU,h],ih]
 refine ⟨s,M',c,k,λ i=>?_⟩;rcases w i with ⟨z,⟨A,B,y⟩,hh,hout⟩
 have r:g (init ((d i).map D))=init ((d i).map D):=(by simp[init,g,x]);have hev':(aU M')^[A] (D (init ((d i).map D)))=D (g z):=(by rw[<- r];simpa[y] using p A (D (init ((d i).map D))));exact ⟨g z,⟨⟨⟨A,hev'⟩,B⟩⟩,by rw[h,hh];rfl,hout⟩
inductive ay (k:ℕ) (Q:Type) where
 | eg (next:Q) | push (i:fj (k+1)) (b:ff) (next:Q)
 | pop (i:fj (k+1)) (onE onF onT:Q) | eh
abbrev a6(k:ℕ):=fj (k+1)->fi ff
abbrev b4(k:ℕ)(Q:Type):=Q × a6 k
def aa{k Q}(P:Q->ay k Q):b4 k Q->Option (b4 k Q)
 | (q,S)=>match P q with
  | .eg c=>D (c,S) | .push i b c=>D (c,V S i (b::S i))
  | .pop i e f t=>match S i with | []=>D (e,S) | false::r=>D (f,V S i r) | true::r=>D (t,V S i r)
  | .eh=>dW
def a7{k Q}(P:Q->ay k Q)(c1_ c:b4 k Q)(t:ℕ):Prop:=∃ m ≤ t,(λ v=>v.bind (aa P))^[m] (D c1_)=D c
lemma a7.refl{k Q}(P:Q->ay k Q)(c):a7 P c c 0:=⟨0,f6,rfl⟩
lemma a7.step{k Q}{P:Q->ay k Q}{c1_ c2_}(h:aa P c1_=D c2_):a7 P c1_ c2_ 1:=⟨1,f6,by simpa using h⟩
lemma a7.trans{k Q}{P:Q->ay k Q}{c1_ c2_ c3_ t1 t2}(g:a7 P c1_ c2_ t1)(h:a7 P c2_ c3_ t2):a7 P c1_ c3_ (t1+t2):=by
 rcases g with ⟨j,i,c⟩;rcases h with ⟨o,p,d⟩;exact ⟨o+j,by omega,by rw[Function.iterate_add_apply,c,d]⟩
lemma a7.mono{k Q}{P:Q->ay k Q}{c1_ c2_ t1 t2}(h:a7 P c1_ c2_ t1)(c:t1<=t2):a7 P c1_ c2_ t2:=by rcases h with ⟨m,d,e⟩;exact ⟨m,f5 d c,e⟩
def ad{k:ℕ}(S:a6 k):ℕ:=∑ i:fj (k+1),(S i).length
lemma bd{k:ℕ}(S:a6 k)(i:fj (k+1))(l:fi ff):ad (V S i l)+(S i).length=ad S+l.length:=by
 unfold ad;rw[<- add_sum_erase univ _ (mem_univ i),<- add_sum_erase univ _ (mem_univ i)];have c:∑ j ∈ univ.erase i,(V S i l j).length=∑ j ∈ univ.erase i,(S j).length:=
  sum_congr rfl λ j d=>by simp[V,ne_of_mem_erase d]
 rw[c,V,eJ];omega
lemma bE{k Q}(P:Q->ay k Q){c1_ c:b4 k Q}(h:aa P c1_=D c):ad c.2<=ad c1_.2+1:=by
 rcases c1_ with ⟨q,S⟩;simp only[aa] at h
 cases d : P q with
 | eg _=>simp[d] at h;rcases h with rfl;dsimp;omega
 | push i b _=>simp[d] at h;rcases h with rfl;have:=bd S i (b::S i);simp at this;dsimp;omega
 | pop i _ _ _=>
  simp[d] at h;cases g : S i with
  | nil=>simp[g] at h;rcases h with rfl;dsimp;omega
  | cons b r=>cases b<;>simp[g] at h<;>rcases h with rfl<;>(have:=bd S i r;simp[g] at this;dsimp;omega)
 | eh=>simp[d] at h
lemma aS{α:Type*}(f:α->Option α):∀ r,(λ v:Option α=>v.bind f)^[r] dW=dW
 | 0=>rfl | r+1=>by rw[eK];exact aS f r
lemma a7.size_le{k Q}{P:Q->ay k Q}{c1_ c:b4 k Q}{t}(h:a7 P c1_ c t):ad c.2<=ad c1_.2+t:=by
 rcases h with ⟨m,o,j⟩
 have d:∀ m c1_ c,(λ v=>v.bind (aa P))^[m] (D c1_)=D c->ad c.2<=ad c1_.2+m:=by
  intro m;induction m with
  | zero=>intro _ _ e;simp at e;subst e;omega
  | succ m ih=>
   intro c1_ c e;rw[eK] at e;cases g : aa P c1_ with
   | none=>simp only[f1,g,aS] at e;cases e
   | some i=>simp only[f1,g] at e;have:=bE P g;have:=ih i c e;omega
 have:=d m c1_ c j;omega
def ak(k n:ℕ):a6 k:=λ i=>if i.val=0 then replicate n N else []
lemma bl(k n:ℕ):ad (ak k n)=n:=by
 unfold ad;rw[sum_eq_single (0:fj (k+1))]
 . simp[ak]
 . intro i _ c;simp[ak,show i.val≠0 from λ h=>c (Fin.ext h)]
 . intro h;exact absurd (f3 0) h
def a8(w:fd):fi OB:=w.map D++[dW]
def a0(c:fi fd):fi OB:=c.flatMap a8
def aj{k:ℕ}(S:a6 k):fi OB:=a0 ((finRange (k+1)).map S)
def ag{k:ℕ}(S:a6 k)(i:fj (k+1)):fi OB:=a0 (((finRange (k+1)).take i.val).map S)
def ap{k:ℕ}(S:a6 k)(i:fj (k+1)):fi OB:=a0 (((finRange (k+1)).drop (i.val+1)).map S)
lemma bv{k:ℕ}(S:a6 k):(aj S).length=ad S+k+1:=by
 unfold aj a0 ad;rw[List.length_flatMap,List.map_map];have:((finRange (k+1)).map ((λ a=>(a8 a).length) ∘ S)).sum=∑ i:fj (k+1),((S i).length+1):=(by rw[<- Fin.sum_univ_def];exact sum_congr rfl λ i _=>by simp[a8]);rw[this,sum_add_distrib,sum_const,card_univ,Fintype.card_fin];simp;omega
lemma b5{k:ℕ}(S:a6 k)(i:fj (k+1)):aj S=ag S i++a8 (S i)++ap S i:=by
 unfold aj ag ap a0;have c:=List.take_append_drop i.val (finRange (k+1));have d:(finRange (k+1)).drop i.val=i::(finRange (k+1)).drop (i.val+1):=(by rw[List.drop_eq_getElem_cons (by simp[i.isLt])];simp);conv_lhs=>rw[<- c,d]
 simp
lemma cy{k:ℕ}(S:a6 k)(i:fj (k+1))(l:fi ff):aj (V S i l)=ag S i++a8 l++ap S i:=by
 rw[b5 (V S i l) i,V,eJ];have o:ag (V S i l) i=ag S i:=by
  unfold ag a0;rw[er,er];apply ew;intro j r;rw[List.mem_iff_getElem] at r;rcases r with ⟨c,d,rfl⟩
  have p:c< i.val:=(by simp at d;omega);simp only[List.getElem_take,List.getElem_finRange];simp[V,eG (show (⟨c,by omega⟩:fj (k+1))≠i from λ h=>by have:=congrArg Fin.val h;dsimp at this;omega)]
 have g:ap (V S i l) i=ap S i:=by
  unfold ap a0;rw[er,er];apply ew;intro j r;rw[List.mem_iff_getElem] at r;rcases r with ⟨c,d,rfl⟩
  have p:i.val+1+c< k+1:=(by simp at d;omega);simp only[List.getElem_drop,List.getElem_finRange];simp[V,eG (show (⟨i.val+1+c,p⟩:fj (k+1))≠i from λ h=>by have:=congrArg Fin.val h;dsimp at this;omega)]
 rw[o,g]
lemma cK(k n:ℕ):G (aj (ak k n))=G ((replicate n N).map D):=by
 have h:finRange (k+1)=⟨0,eQ k⟩::(finRange (k+1)).drop 1:=by rw[<- List.drop_zero (l:=finRange (k+1)),List.drop_eq_getElem_cons (by simp)];simp
 have c:∀(d:fi (fj (k+1))),(∀ j ∈ d,j.val≠0)->(d.map (ak k n)).flatMap a8=replicate d.length dW:=by
  intro d;induction d with | nil=>intro _;rfl | cons j d ih=>
   intro g;simp[a8,ak,g j List.mem_cons_self,ih (λ x o=>g x (List.mem_cons_of_mem _ o)),em]
 have i:∀ j ∈ (finRange (k+1)).drop 1,j.val≠0:=by intro j g;rw[List.mem_iff_getElem] at g;rcases g with ⟨_,_,rfl⟩;simp
 rw[show aj (ak k n)=(replicate n N).map D++replicate (k+1) dW by
  unfold aj a0;rw[h,List.map_cons,ep,c _ i];simp[a8,ak,em]]
 exact cX _ (k+1)
inductive bt (k:ℕ) (Q:Type) where
 | e5 (rem:fj (k+2)) (b:ff) (next:Q) | e6 (i:fj (k+1)) (onE onF onT:Q) | e7
inductive aY (k:ℕ) (Q:Type) where
 | ee (q:Q) | ef (r:fj (k+2)) (cont:bt k Q)
 | e4 (rem:fj (k+2)) (c:OB) (next:Q) | shiftRM (rem:fj (k+2)) (c:OB) (next:Q)
 | dY (rem:fj (k+2)) (next:Q) | shiftLG (rem:fj (k+2)) (next:Q)
 | shiftLW (rem:fj (k+2)) (x:OB) (next:Q) | shiftLA (rem:fj (k+2)) (next:Q)
 | e3 (r:fj (k+2)) (next:Q) | dZ (r:fj (k+2)) (next:Q) | e8
instance {k Q} [Inhabited Q]:Inhabited (aY k Q):=⟨.ee default⟩
@[simp] lemma d7{k Q}[fh Q]:(default:aY k Q)=.ee default:=rfl
noncomputable instance {k Q} [Fintype Q]:Fintype (aY k Q):=by
 classical
 let e1:bt k Q ↪ (fj (k+2) × ff × Q) ⊕ (fj (k+1) × Q × Q × Q) ⊕ Unit:=⟨λ | .e5 r b q=>.inl (r,b,q) | .e6 i e f t=>.inr (.inl (i,e,f,t)) | .e7=>.inr (.inr ()),
   λ a b h=>by cases a<;>cases b<;>simp_all⟩
 haveI:Fintype (bt k Q):=Fintype.ofInjective e1 e1.2
 let e2:aY k Q ↪ (Q ⊕ fj (k+2) × bt k Q) ⊕ (fj 3 × fj (k+2) × OB × Q) ⊕ (fj 5 × fj (k+2) × Q) ⊕ Unit:=⟨fun
   | .ee q=>.inl (.inl q) | .ef r c=>.inl (.inr (r,c)) | .e4 r c q=>.inr (.inl (0,r,c,q)) | .shiftRM r c q=>.inr (.inl (1,r,c,q)) | .shiftLW r x q=>.inr (.inl (2,r,x,q)) | .dY r q=>.inr (.inr (.inl (0,r,q))) | .shiftLG r q=>.inr (.inr (.inl (1,r,q))) | .shiftLA r q=>.inr (.inr (.inl (2,r,q))) | .e3 r q=>.inr (.inr (.inl (3,r,q))) | .dZ r q=>.inr (.inr (.inl (4,r,q))) | .e8=>.inr (.inr (.inr ())),
   λ a b h=>by cases a<;>cases b<;>simp_all⟩
 exact Fintype.ofInjective e2 e2.2
def a9{k Q}[fh Q](P:Q->ay k Q):ek OB (aY k Q):=λ q a=>match q with
 | .ee s=>match P s with | .eg d=>D (.ee d,.write a) | .push i b d=>D (.ef ⟨i.val,by omega⟩ (.e5 ⟨k+1-i.val,by omega⟩ b d),.write a) | .pop i e f t=>D (.ef ⟨i.val,by omega⟩ (.e6 i e f t),.write a) | .eh=>D (.ef ⟨k,eN (eP k)⟩ .e7,.write a)
 | .ef r h=>match hr:r.val with
  | 0=>match h with
   | .e5 g b d=>D (.e4 g (D b) d,.write a)
   | .e6 i e f t=>match a with | none=>D (.e3 ⟨i.val,by omega⟩ e,.write dW) | some false=>D (.dY ⟨k+1-i.val,by omega⟩ f,.write (D dV)) | some true=>D (.dY ⟨k+1-i.val,by omega⟩ t,.write (D N))
   | .e7=>D (.e8,.write a)
  | r'+1=>match a with | none=>D (.ef ⟨r',by have:=r.isLt;omega⟩ h,.move .right) | some _=>D (.ef r h,.move .right)
 | .e4 g c d=>match hrem:g.val with
  | 0=>D (.e3 ⟨k+1,eO _⟩ d,.move .right)
  | rem'+1=>match a with | none=>D (.shiftRM ⟨rem',by have:=g.isLt;omega⟩ dW d,.write c) | some x=>D (.shiftRM g (D x) d,.write c)
 | .shiftRM g c d=>D (.e4 g c d,.move .right) | .dY g d=>D (.shiftLG g d,.move .right)
 | .shiftLG g d=>match hrem:g.val with
  | 0=>D (.e3 ⟨k+1,eO _⟩ d,.move .left)
  | rem'+1=>match a with | none=>D (.shiftLW ⟨rem',by have:=g.isLt;omega⟩ dW d,.move .left) | some x=>D (.shiftLW g (D x) d,.move .left)
 | .shiftLW g x d=>D (.shiftLA g d,.write x)
 | .shiftLA g d=>match g.val with | 0=>D (.e3 ⟨k+1,eO _⟩ d,.move .right) | _+1=>D (.dY g d,.move .right)
 | .e3 r d=>D (.dZ r d,.move .left)
 | .dZ r d=>match a with
  | some _=>D (.dZ r d,.move .left)
  | none=>match hr:r.val with | 0=>D (.ee d,.move .right) | r'+1=>D (.dZ ⟨r',by have:=r.isLt;omega⟩ d,.move .left)
 | .e8=>dW
abbrev aD{k Q}(q:aY k Q)(L R:LB):Cfg OB (aY k Q):=⟨q,mk' L R⟩
abbrev E0:LB:=G []
abbrev c0{k Q}(q:aY k Q)(r:fi OB):=aD q E0 (G r)
abbrev cA{k Q}(q:aY k Q)(l:fi OB)(R:LB):=aD q (ac l E0) R
section DSCProofs
variable {k:ℕ} {Q:Type} [Inhabited Q] (P:Q->ay k Q)
abbrev E:LB:=E0
abbrev R_:=an (a9 P)
abbrev tk(S:a6 k)(i:ℕ):=((finRange (k+1)).take i).map S
abbrev dr(S:a6 k)(i:ℕ):=((finRange (k+1)).drop i).map S
abbrev al(S:a6 k):=(finRange (k+1)).map S
lemma dB(c:bt k Q):∀(d:fi fd) r (g:r<=k+1) (_:d.length=r) (L R:LB),R_ P (aD (.ef ⟨r,eN g⟩ c) L (ac (a0 d) R)) (aD (.ef ⟨0,eQ _⟩ c) (ac (Y (a0 d)) L) R) (a0 d).length:=by
 intro d;induction d with
 | nil=>intro r g h L R;subst h;exact an.refl _ _
 | cons w d ih=>
  intro r g h L R;subst h;simp only[es] at g;have i:R_ P (aD (.ef ⟨d.length+1,eN g⟩ c) L (ac (w.map D++[dW]++a0 d) R)) (aD (.ef ⟨d.length+1,eN g⟩ c) (ac (Y (w.map D)) L) (ac (dW::a0 d) R)) w.length:=⟨(w.map D).length,by simp,by
    simpa[eL] using dl (a9 P) (.ef ⟨d.length+1,eN g⟩ c) Option.isSome
     (λ a p=>by cases a<;>simp[a9] at p ⊢) (w.map D) (λ x s=>by rcases mem_map.mp s with ⟨_,_,rfl⟩;rfl) L (ac (dW::a0 d) R)⟩
  have j:step (a9 P) (aD (.ef ⟨d.length+1,eN g⟩ c) (ac (Y (w.map D)) L) (ac (dW::a0 d) R))=D (aD (.ef ⟨d.length,by omega⟩ c) ((ac (Y (w.map D)) L).cons dW) (ac (a0 d) R)):=(by simp[step,a9,aD,ac,append]);have o:=(i.trans (an.step j)).trans (ih d.length (by omega) rfl ((ac (Y (w.map D)) L).cons dW) R);simpa[a0,a8,ac,eL,append] using o.mono (by simp[a0,a8];omega)
lemma c7(c:bt k Q)(S:a6 k)(i:fj (k+1)):R_ P (c0 (.ef ⟨i.val,by omega⟩ c) (aj S)) (cA (.ef ⟨0,eQ _⟩ c) (Y (ag S i)) (G (a8 (S i)++ap S i))) (ag S i).length:=by
 have h:=dB P c (tk S i.val) i.val (by omega) (by simp[tk,Nat.min_eq_left (Nat.le_of_lt i.isLt)]) E (G (a8 (S i)++ap S i));change R_ P (aD (.ef ⟨i.val,by omega⟩ c) E (ac (ag S i) (G (a8 (S i)++ap S i)))) _ _ at h
 rwa[show ac (ag S i) (G (a8 (S i)++ap S i))=G (aj S) by
  rw[ac,G,eM];congr 1;simpa using (b5 S i).symm] at h
lemma dm(c:Q):∀(d:fi fd) r (h:r<=k+1) (_:d.length=r) (R:LB),R_ P ⟨.dZ ⟨r,eN h⟩ c,(mk' (ac (Y (a0 d)) E) R).move .left⟩ (aD (.ee c) E (ac (a0 d) R)) ((a0 d).length+1):=by
 intro d;refine reverseRecOn d ?_ ?_
 . intro r h i R;subst i;exact (an.step (by simp[step,a9,aD,ac,E,G,a0,append])).mono (by omega)
 . intro ws' w ih r h i R;have g:ws'.length+1=r:=(by simpa using i);subst g;rw[show a0 (ws'++[w])=a0 ws'++w.map D++[dW] by simp[a0,a8]];have j:step (a9 P) ⟨.dZ ⟨ws'.length+1,eN h⟩ c,(mk' (ac (Y (a0 ws'++w.map D++[dW])) E) R).move .left⟩=D ⟨.dZ ⟨ws'.length,by omega⟩ c,(mk' (ac (Y (w.map D)) (ac (Y (a0 ws')) E)) (R.cons dW)).move .left⟩:=by
    simp[step,a9,ac,E,G,eL,append]
   have o:R_ P ⟨.dZ ⟨ws'.length,by omega⟩ c,(mk' (ac (Y (w.map D)) (ac (Y (a0 ws')) E)) (R.cons dW)).move .left⟩ ⟨.dZ ⟨ws'.length,by omega⟩ c,(mk' (ac (Y (a0 ws')) E) (ac (w.map D) (R.cons dW))).move .left⟩ w.length:=⟨(w.map D).length,by simp,dx (a9 P) (.dZ ⟨ws'.length,by omega⟩ c) Option.isSome
     (λ a s=>by cases a<;>simp[a9] at s ⊢) (w.map D) (λ x t=>by rcases mem_map.mp t with ⟨_,_,rfl⟩;rfl) _ _⟩
   have p:=((an.step j).trans o).trans (ih ws'.length (by omega) rfl (ac (w.map D) (R.cons dW)));simpa[ac,eL,b6] using p.mono (by omega)
lemma c8(c:Q)(d:fi fd) r(g:r<=k+1)(i:d.length=r)(R:LB):R_ P (cA (.e3 ⟨r,eN g⟩ c) (Y (a0 d)) R) (aD (.ee c) E (ac (a0 d) R)) ((a0 d).length+2):=by
 have h:step (a9 P) (cA (.e3 ⟨r,eN g⟩ c) (Y (a0 d)) R)=D ⟨.dZ ⟨r,eN g⟩ c,(mk' (ac (Y (a0 d)) E) R).move .left⟩:=(by simp[step,a9,aD]);exact ((an.step h).trans (dm P c d r g i R)).mono (by omega)
lemma ch(d:Q):∀(g:fd) r (h:r+1<=k+1) (c:OB) (L R:LB),R_ P (aD (.e4 ⟨r+1,eN h⟩ c d) L (ac (a8 g) R)) (aD (.e4 ⟨r,by omega⟩ dW d) (ac (Y (c::g.map D)) L) R) (2*(g.length+1))
 | [],r,h,c,L,R=>⟨2,by omega,by
  rw[dj];simp[aU,step,a9,aD,ac,a8,append]⟩
 | x::g,r,h,c,L,R=>by have i:R_ P (aD (.e4 ⟨r+1,eN h⟩ c d) L (ac (a8 (x::g)) R)) (aD (.e4 ⟨r+1,eN h⟩ (D x) d) (L.cons c) (ac (a8 g) R)) 2:=⟨2,f6,by rw[dj];simp[aU,step,a9,aD,ac,a8,append]⟩;simpa[ac,eL,b6] using (i.trans (ch d g r h (D x) (L.cons c) R)).mono (by omega)
lemma bY(d:Q):∀(g:fi fd) (_:g≠[]) r (i:r<=k+1) (_:g.length=r) (c:OB) (L:LB),R_ P (aD (.e4 ⟨r,eN i⟩ c d) L (G (a0 g))) (aD (.e4 ⟨0,eQ _⟩ dW d) (ac (c::a0 g).dropLast.reverse L) E) (2*(a0 g).length)
 | [],hne,_,_,_,_,_=>absurd rfl hne
 | w::g,_,r,i,hj,c,L=>by
  subst hj;simp only[es] at i;have j:=ch P d w g.length i c L (G (a0 g));rw[show ac (a8 w) (G (a0 g))=G (a8 w++a0 g) from eM _ _] at j;cases g with
  | nil=>
   have h:(c::(w.map D++[dW])).dropLast=c::w.map D:=(by rw[show c::(w.map D++[dW])=(c::w.map D)++[dW] from rfl,List.dropLast_append_of_ne_nil (by simp),List.dropLast_singleton,append_nil]);simpa[a0,a8,h] using j
  | cons w' ws'=>
   have o:=bY d (w'::ws') (by simp) (ws'.length+1) (by simp only[es] at i;omega) rfl dW (ac (Y (c::w.map D)) L);have h:(c::a0 (w::w'::ws')).dropLast=(c::w.map D)++(dW::a0 (w'::ws')).dropLast:=(by rw[show c::a0 (w::w'::ws')=(c::w.map D)++(dW::a0 (w'::ws')) by simp[a0,a8],List.dropLast_append_of_ne_nil (by simp)]);rw[h];simpa[a0,a8,b6,ac,eL] using (j.trans o).mono (by simp[a0,a8];omega)
lemma ci(c:Q):∀(g:fd) r (h:r+1<=k+1) (d:OB) (L R:LB),R_ P (aD (.dY ⟨r+1,eN h⟩ c) L (ac (d::a8 g) R)) (aD (match r with | 0=>.e3 ⟨k+1,eO _⟩ c | r'+1=>.dY ⟨r'+1,by omega⟩ c) (ac (Y (a8 g)) L) (R.cons dW)) (4*(g.length+1))
 | [],r,h,d,L,R=>⟨4,by omega,by
  rw[dz];cases r<;>simp[aU,step,a9,aD,ac,a8,append,-Fin.mk_one]⟩
 | x::g,r,h,d,L,R=>by have i:R_ P (aD (.dY ⟨r+1,eN h⟩ c) L (ac (d::a8 (x::g)) R)) (aD (.dY ⟨r+1,eN h⟩ c) (L.cons (D x)) (ac (D x::a8 g) R)) 4:=⟨4,f6,by rw[dz];simp[aU,step,a9,aD,ac,a8,append]⟩;simpa[a8,ac,b6] using (i.trans (ci c g r h (D x) (L.cons (D x)) R)).mono (by omega)
lemma bZ(c:Q):∀(g:fi fd) (_:g≠[]) r (h:r<=k+1) (_:g.length=r) (d:OB) (L:LB),R_ P (aD (.dY ⟨r,eN h⟩ c) L (G (d::a0 g))) (aD (.e3 ⟨k+1,eO _⟩ c) (ac (Y (a0 g)) L) E) (4*(a0 g).length)
 | [],hne,_,_,_,_,_=>absurd rfl hne
 | w::g,_,r,h,hj,d,L=>by
  subst hj;simp only[es] at h;have i:=ci P c w g.length h d L (G (a0 g));rw[show ac (d::a8 w) (G (a0 g))=G (d::(a8 w++a0 g)) from eM _ _] at i;cases g with
  | nil=>simpa[a0,a8,E,G,cons_mk] using i
  | cons w' ws'=>
   have hr':ws'.length+1<=k+1:=(by simp only[es] at h;omega);have j:=bZ c (w'::ws') (by simp) (ws'.length+1) hr' rfl dW (ac (Y (a8 w)) L);have h1':R_ P (aD (.dY ⟨ws'.length+1+1,eN h⟩ c) L (G (d::a0 (w::w'::ws')))) (aD (.dY ⟨ws'.length+1,by omega⟩ c) (ac (Y (a8 w)) L) (G (dW::a0 (w'::ws')))) (4*(w.length+1)):=(by simpa[a0,G,cons_mk] using i);simpa[a0,a8,ac,eL] using (h1'.trans j).mono (by simp[a0,a8];omega)
lemma dC(c1_ R:b4 k Q)(h:aa P c1_=D R):R_ P (c0 (.ee c1_.1) (aj c1_.2)) (c0 (.ee R.1) (aj R.2)) (5*(ad c1_.2+k)+12):=by
 rcases c1_ with ⟨q,S⟩;dsimp only;simp only[aa] at h;have t:=bv S
 cases A : P q with
 | eh=>simp[A] at h | eg g=>simp only[A,f2] at h;subst h;exact (an.step (by simp[step,a9,aD,A])).mono (by omega)
 | push i b g=>
  simp only[A,f2] at h;subst h;let S':=V S i (b::S i);let tail:=S i::dr S (i.val+1);have o:tail.length=k+1-i.val:=(by simp[tail,dr];omega);have d:a0 tail=a8 (S i)++ap S i:=(by simp[tail,dr,a0,ap]);have j:(ag S i).length+(a0 tail).length=ad S+k+1:=by have:=f7 List.length (b5 S i);rw[t] at this;have h2:(a0 tail).length=(a8 (S i)).length+(ap S i).length:=(by rw[d,et]);simp only[et] at this;omega
  have r:=c6 (c1_:=c0 (.ee q) (aj S)) (c7 P (.e5 ⟨k+1-i.val,by omega⟩ b g) S i) (by simp[step,a9,aD,A]);have U:=bY P g tail (by simp[tail]) (k+1-i.val) (by omega) o (D b) (ac (Y (ag S i)) E);rw[d] at U;have B:=c6 (c1_:=cA (.ef ⟨0,eQ _⟩ (.e5 ⟨k+1-i.val,by omega⟩ b g)) (Y (ag S i)) (G (a8 (S i)++ap S i))) U (by simp[step,a9,aD]);have h0:∀(ws:fi fd) (_:ws≠[]) (c:OB),(c::a0 ws).dropLast++[dW]=c::a0 ws:=by
   intro ws h9 c;refine reverseRecOn ws (λ h=>absurd rfl h) (λ ws' w _ _=>?_) h9
   rw[show c::a0 (ws'++[w])=(c::a0 ws'++w.map D)++[dW] by simp[a0,a8],List.dropLast_append_of_ne_nil (by simp),List.dropLast_singleton,append_nil]
  have C:(ac (D b::(a8 (S i)++ap S i)).dropLast.reverse (ac (Y (ag S i)) E)).cons dW=ac (Y (aj S')) E:=by
   rw[<- d];simp only[ac,<- eL,<- List.reverse_append];change append (dW::Y (ag S i++(D b::a0 tail).dropLast)) E=_
   rw[show dW::Y (ag S i++(D b::a0 tail).dropLast)=(Y (ag S i++((D b::a0 tail).dropLast++[dW]))) by simp,h0 tail (by simp[tail]) (D b),d];congr 2;simpa[S',a8] using (cy S i (b::S i)).symm
  have h7:=c8 P g (al S') (k+1) f6 (by simp[al]) E;change R_ P (aD (.e3 ⟨k+1,eO _⟩ g) (ac (Y (aj S')) E) E) (aD (.ee g) E (ac (aj S') E)) ((aj S').length+2) at h7;rw[<- C] at h7;have h3:=c6 (c1_:=aD (.e4 ⟨0,eQ _⟩ dW g) (ac (D b::(a8 (S i)++ap S i)).dropLast.reverse (ac (Y (ag S i)) E)) E) h7 (by simp[step,a9,aD,E,G]);have hlenS':(aj S').length=ad S+k+2:=by dsimp[S'];rw[bv];have:=bd S i (b::S i);simp at this;omega
  simpa[aj,ac,E,G,eM] using ((r.trans B).trans h3).mono (by rw[hlenS',<- d];omega)
 | pop i z L M=>
  have s:=b5 S i;have j:(ag S i).length+(S i).length+1+(ap S i).length=ad S+k+1:=by have:=f7 List.length s;simp[t,a8] at this;omega
  have r:=c6 (c1_:=c0 (.ee q) (aj S)) (c7 P (.e6 i z L M) S i) (by simp[step,a9,aD,A]);cases F : S i with
  | nil=>
   simp only[A,F,f2] at h;subst h;rw[F] at r;simp only[a8] at r;have B:=c6 (c1_:=cA (.ef ⟨0,eQ _⟩ (.e6 i z L M)) (Y (ag S i)) (G (dW::ap S i))) (c8 P z (tk S i.val) i.val (by omega) (by simp[tk]) (G (dW::ap S i))) (by simp[step,a9,aD,E,G,ag]);have hc:=r.trans B;have h5:ac (a0 (tk S i.val)) (G (dW::ap S i))=G (aj S):=(by rw[ac,G,eM];congr 1;simpa[F,a8,ag,tk] using s.symm);rw[h5] at hc;exact hc.mono (by change (ag S i).length+1+((ag S i).length+2+1)<=_;omega)
  | cons b p=>
   let S':=V S i p;let tail:=p::dr S (i.val+1);have o:tail.length=k+1-i.val:=(by simp[tail,dr];omega);have d:a0 tail=a8 p++ap S i:=(by simp[tail,dr,a0,ap]);have hlenS':(aj S').length=ad S+k:=by dsimp[S'];rw[bv];have:=bd S i p;simp[F] at this;omega
   have h1:aj S'=ag S i++a0 tail:=(by rw[d,<- el];exact cy S i p);have x:∀ g,R_ P (cA (.dY ⟨k+1-i.val,by omega⟩ g) (Y (ag S i)) (G (D b::a0 tail)))
    (c0 (.ee g) (aj S')) (4*(a0 tail).length+(aj S').length+2):=λ g=>by
    have U:=bZ P g tail (by simp[tail]) (k+1-i.val) (by omega) o (D b) (ac (Y (ag S i)) E);have h6:=c8 P g (al S') (k+1) f6 (by simp[al]) E;simp only[ac,<- eL,<- List.reverse_append,<- h1] at U;simpa[cA,c0,aj,ac,E0,E,G,eM,eY] using U.trans h6
   have h8:∀ y,step (a9 P) (cA (.ef ⟨0,eQ _⟩ (.e6 i z L M)) (Y (ag S i)) (G (D b::a0 tail)))=D (cA (.dY ⟨k+1-i.val,by omega⟩ y) (Y (ag S i)) (G (D b::a0 tail)))->
    R_ P (c0 (.ee q) (aj S)) (c0 (.ee y) (aj S')) (5*(ad S+k)+12):=λ y K=>by
    rw[F,show a8 (b::p)++ap S i=D b::a0 tail by simp[d,a8]] at r;exact (r.trans (c6 (c1_:=_) (x y) K)).mono (by rw[F] at j;simp[d,a8] at j ⊢;rw[hlenS'];omega)
   cases b<;>(simp only[A,F,f2] at h;subst h;exact h8 _ (by simp[step,a9,aD,E,G]))
lemma dg:∀ m (c1_ c:b4 k Q),(λ v=>v.bind (aa P))^[m] (D c1_)=D c->ad c.2<=ad c1_.2+m/\ R_ P (c0 (.ee c1_.1) (aj c1_.2)) (c0 (.ee c.1) (aj c.2)) (m*(5*(ad c1_.2+m+k)+12))
 | 0,c1_,c,he=>by simp at he;subst he;exact ⟨by omega,by simpa using an.refl _ _⟩
 | m+1,c1_,c,he=>by
  rw[eK] at he;cases g : aa P c1_ with
  | none=>simp only[f1,g,aS] at he;cases he
  | some d=>
   simp only[f1,g] at he;have j:=bE P g;rcases dg m d c he with ⟨i,h⟩
   have:m*(5*(ad d.2+m+k)+12)<=m*(5*(ad c1_.2+(m+1)+k)+12):=eS m (by omega);exact ⟨by omega,((dC P c1_ d g).trans h).mono (by nlinarith)⟩
end DSCProofs
theorem cl{k Q}[Fintype Q][fh Q]{j:ℕ->fd}(P:Q->ay k Q)(c d:ℕ)(w:∀ n,∃ z,a7 P (default,ak k n) z (c*(n+1)^d)/\P z.1=.eh/\z.2 (Fin.last k)=j n):PolyTransduces (λ n=>replicate n N) j:=by
 let C:=c*(5*(1+c+k)+12)+(1+c+k+4);let K:=2*(d+1);apply bR (a9 P) C K;intro n;rcases w n with ⟨z,⟨g,y,A⟩,hh,hout⟩
 rcases dg P g (default,ak k n) z A with ⟨B,o⟩
 rw[bl] at B o;let last:fj (k+1):=Fin.last k;have i:ap z.2 last=[]:=(by unfold ap a0;rw[List.drop_eq_nil_iff.mpr (by simp[last])];rfl);have r:=c6 (c1_:=c0 (.ee z.1) (aj z.2)) (c7 P .e7 z.2 last) (by simp[step,a9,aD,hh,last,Fin.val_last]);simp only[i,append_nil] at r;have L:step (a9 P) (cA (.ef ⟨0,eQ _⟩ .e7) (Y (ag z.2 last)) (G (a8 (z.2 last))))=D (cA .e8 (Y (ag z.2 last)) (G (a8 (z.2 last)))):=(by simp[step,a9,aD]);have p:(init ((replicate n N).map D):Cfg OB (aY k Q))=c0 (.ee default) (aj (ak k n)):=(by simp only[init,mk₁,mk₂,d7,aD,E0];congr 2;exact (cK k n).symm);refine ⟨cA .e8 (Y (ag z.2 last)) (G (a8 (z.2 last))),?_,rfl,by simp[aD,a8,last,hout,show G ((j n).map D++[dW])=G ((j n).map D) from cX _ 1]⟩
 rw[p];have s:(ag z.2 last).length<=ad z.2+k+1:=by have:=f7 List.length (b5 z.2 last);simp[bv] at this;omega
 refine ((o.trans r).trans (an.step L)).mono ?_
 simp only[eu];let E:=(n+1)^(d+1);have h:1<=E:=eC _ _ (eQ n);have M:n+1<=E:=(by simpa[E] using eD (Nat.succ_ne_zero d) (n+1));have t:g<=c*E:=f5 y (eS c (eZ (eQ n) (eP d)));have x:E*E=(n+1)^K:=(by simp only[E,K,<- Nat.pow_add,two_mul]);have S:g*(5*(n+g+k)+12)<=c*(5*(1+c+k)+12)*(E*E):=by
  have F:5*(n+g+k)+12<=(5*(1+c+k)+12)*E:=by have:=eT k h;have:=eT 12 h;nlinarith
  exact f5 (Nat.mul_le_mul t F) (by ring_nf;exact f6)
 have F:(ag z.2 last).length+1+1<=(1+c+k+4)*(E*E):=by
  have R:(ag z.2 last).length+1+1<=(1+c+k+4)*E:=by have:=eT k h;have:=eT 4 h;nlinarith
  exact f5 R (eS _ (eT E h))
 rw[<- x];dsimp[C];nlinarith
abbrev Z(n:ℕ):fd:=replicate n N
structure a5 (k:ℕ) where
 Q:Type
 [fin:Fintype Q]
 [dec:DecidableEq Q]
 start:Q
 eh:Q
 act:Q->ay k Q
 e9:act eh=.eh
instance {k} (P:a5 k):Fintype P.Q:=P.fin
instance {k} (P:a5 k):DecidableEq P.Q:=P.dec
def a5.Eval{k:ℕ}(P:a5 k)(c d:a6 k)(t:ℕ):Prop:=a7 P.act (P.start,c) (P.eh,d) t
lemma a5.Eval.mono{k}{P:a5 k}{c d:a6 k}{t1 t2}(h:P.Eval c d t1)(g:t1<=t2):P.Eval c d t2:=a7.mono h g
lemma a5.Eval.size_le{k}{P:a5 k}{c d:a6 k}{t}(h:P.Eval c d t):ad d<=ad c+t:=a7.size_le h
theorem a5.toPolyTransduces{k}{g:ℕ->fd}(P:a5 k)(c d:ℕ)(h:∀ n,∃ S,P.Eval (ak k n) S (c*(n+1)^d)/\S (Fin.last k)=g n):PolyTransduces (λ n=>Z n) g:=by
 letI:fh P.Q:=⟨P.start⟩
 exact cl P.act c d λ n=>let ⟨S,hev,hout⟩:=h n;⟨(P.eh,S),hev,P.e9,hout⟩
def aT{k Q1 Q2}(f:Q1->Q2)(onHalt:ay k Q2):ay k Q1->ay k Q2
 | .eg q=>.eg (f q) | .push i b q=>.push i b (f q) | .pop i e f' t=>.pop i (f e) (f f') (f t) | .eh=>onHalt
lemma cj{k Q1 Q2}(s:Q1->ay k Q1)(x:Q2->ay k Q2)(f:Q1->Q2)(g:ay k Q2)(B:∀ q,x (f q)=aT f g (s q)){c1_ d:b4 k Q1}{t}(h:a7 s c1_ d t):a7 x (f c1_.1,c1_.2) (f d.1,d.2) t:=by
 rcases h with ⟨m,z,A⟩;refine ⟨m,z,?_⟩
 have o:∀ m (c1_:b4 k Q1),(λ v=>v.bind (aa s))^[m] (D c1_)=D d->(λ v=>v.bind (aa x))^[m] (D (f c1_.1,c1_.2))=D (f d.1,d.2):=by
  intro m;induction m with
  | zero=>intro c1_ e;simp only[Function.iterate_zero_apply,f2] at e ⊢;subst e;rfl
  | succ m ih=>
   intro c1_ e;rw[eK] at e ⊢;cases c : aa s c1_ with
   | none=>simp only[f1,c,aS] at e;cases e
   | some j=>
    simp only[f1,c] at e;have y:aa x (f c1_.1,c1_.2)=D (f j.1,j.2):=by
     rcases c1_ with ⟨q,S⟩;simp only[aa,B] at c ⊢
     cases w : s q with
     | eg _=>simp only[w,aT,f2] at c ⊢;subst c;rfl | push _ _ _=>simp only[w,aT,f2] at c ⊢;subst c;rfl
     | pop i _ _ _=>
      simp only[w,aT] at c ⊢;cases p : S i with
      | nil=>simp only[p,f2] at c ⊢;subst c;rfl
      | cons b r=>cases b<;>(simp only[p,f2] at c ⊢;subst c;rfl)
     | eh=>simp[w] at c
    simp only[f1,y];exact ih j e
 exact o m c1_ A
lemma bu{k Q2}{d:a5 k}(g:Q2->ay k Q2)(f:d.Q->Q2)(c:Q2)(i:∀ q,g (f q)=aT f (.eg c) (d.act q)){S1_ S2_ t}(h:d.Eval S1_ S2_ t):a7 g (f d.start,S1_) (c,S2_) (t+1):=(cj d.act g f (.eg c) i h).trans (a7.step (by simp[aa,i,d.e9,aT]))
def aP{k:ℕ}:a5 k:=⟨Unit,(),(),λ _=>.eh,rfl⟩
lemma c9{k}(S:a6 k):aP.Eval S S 0:=a7.refl _ _
def ae{k:ℕ}(i:fj (k+1))(b:ff):a5 k:=⟨ff,dV,N,λ | false=>.push i b N | true=>.eh,rfl⟩
lemma ao{k}(i:fj (k+1))(b:ff)(S:a6 k):(ae i b).Eval S (V S i (b::S i)) 1:=a7.step (by simp[ae,aa])
def dL{k:ℕ}(d c:a5 k):a5 k where
 Q:=d.Q ⊕ c.Q;start:=.inl d.start;eh:=.inr c.eh
 act | .inl q=>aT .inl (.eg (.inr c.start)) (d.act q) | .inr q=>aT .inr .eh (c.act q)
 e9:=by simp[c.e9,aT]
instance {k}:Append (a5 k):=⟨dL⟩
lemma I{k}{i c:a5 k}{d g h:a6 k}{t1 t2}(j:i.Eval d g t1)(o:c.Eval g h t2):(i++c).Eval d h (t1+1+t2):=(bu (i++c).act Sum.inl (.inr c.start) (λ _=>rfl) j).trans (cj c.act (i++c).act Sum.inr .eh (λ _=>rfl) o)
def aO{k:ℕ}(i:fj (k+1))(c d g:a5 k):a5 k where
 Q:=ff ⊕ (c.Q ⊕ d.Q ⊕ g.Q);start:=.inl dV;eh:=.inl N
 act
  | .inl false=>.pop i (.inr (.inl c.start)) (.inr (.inr (.inl d.start))) (.inr (.inr (.inr g.start))) | .inl true=>.eh | .inr (.inl q)=>aT (λ x=>.inr (.inl x)) (.eg (.inl N)) (c.act q) | .inr (.inr (.inl q))=>aT (λ x=>.inr (.inr (.inl x))) (.eg (.inl N)) (d.act q) | .inr (.inr (.inr q))=>aT (λ x=>.inr (.inr (.inr x))) (.eg (.inl N)) (g.act q)
 e9:=rfl
lemma dH{k}{i:fj (k+1)}{c d g:a5 k}{S S':a6 k}{t}(j:S i=[])(h:c.Eval S S' t):(aO i c d g).Eval S S' (t+2):=((a7.step (P:=(aO i c d g).act) (by simp[aO,aa,j])).trans (bu (aO i c d g).act (λ x=>Sum.inr (Sum.inl x)) (Sum.inl N) (λ _=>rfl) h)).mono (by omega)
lemma bm{k}{i:fj (k+1)}{d c g:a5 k}{S S':a6 k}{r t}(j:S i=dV::r)(h:c.Eval (V S i r) S' t):(aO i d c g).Eval S S' (t+2):=((a7.step (P:=(aO i d c g).act) (by simp[aO,aa,j])).trans (bu (aO i d c g).act (λ x=>Sum.inr (Sum.inr (Sum.inl x))) (Sum.inl N) (λ _=>rfl) h)).mono (by omega)
lemma bw{k}{i:fj (k+1)}{d g c:a5 k}{S S':a6 k}{r t}(j:S i=N::r)(h:c.Eval (V S i r) S' t):(aO i d g c).Eval S S' (t+2):=((a7.step (P:=(aO i d g c).act) (by simp[aO,aa,j])).trans (bu (aO i d g c).act (λ x=>Sum.inr (Sum.inr (Sum.inr x))) (Sum.inl N) (λ _=>rfl) h)).mono (by omega)
def ai{k:ℕ}(i:fj (k+1))(c d:a5 k):a5 k where
 Q:=ff ⊕ (c.Q ⊕ d.Q);start:=.inl dV;eh:=.inl N
 act
  | .inl false=>.pop i (.inl N) (.inr (.inl c.start)) (.inr (.inr d.start)) | .inl true=>.eh | .inr (.inl q)=>aT (λ x=>.inr (.inl x)) (.eg (.inl dV)) (c.act q) | .inr (.inr q)=>aT (λ x=>.inr (.inr x)) (.eg (.inl dV)) (d.act q)
 e9:=rfl
lemma aM{k}{i:fj (k+1)}{c d:a5 k}{S:a6 k}(g:S i=[]):(ai i c d).Eval S S 1:=a7.step (by simp[ai,aa,g])
lemma bn{k}{i:fj (k+1)}{c h:a5 k}{S d g:a6 k}{r t1 t2}(p:S i=dV::r)(j:c.Eval (V S i r) d t1)(o:(ai i c h).Eval d g t2):(ai i c h).Eval S g (t1+t2+2):=(((a7.step (P:=(ai i c h).act) (by simp[ai,aa,p])).trans (bu (ai i c h).act (λ x=>Sum.inr (Sum.inl x)) (Sum.inl dV) (λ _=>rfl) j)).trans o).mono (by omega)
lemma aE{k}{i:fj (k+1)}{h c:a5 k}{S d g:a6 k}{r t1 t2}(p:S i=N::r)(j:c.Eval (V S i r) d t1)(o:(ai i h c).Eval d g t2):(ai i h c).Eval S g (t1+t2+2):=(((a7.step (P:=(ai i h c).act) (by simp[ai,aa,p])).trans (bu (ai i h c).act (λ x=>Sum.inr (Sum.inr x)) (Sum.inl dV) (λ _=>rfl) j)).trans o).mono (by omega)
def aG{k:ℕ}(i:fj (k+1))(c:a5 k):a5 k where
 Q:=ff ⊕ c.Q;start:=.inl dV;eh:=.inl N
 act
  | .inl false=>.pop i (.inl N) (.inl N) (.inr c.start) | .inl true=>.eh | .inr q=>aT .inr (.eg (.inl dV)) (c.act q)
 e9:=rfl
lemma cQ{k}{i:fj (k+1)}{c:a5 k}{S:a6 k}(d:S i=[]):(aG i c).Eval S S 1:=a7.step (by simp[aG,aa,d])
lemma bf{k}{i:fj (k+1)}{c:a5 k}{S:a6 k}{r}(d:S i=dV::r):(aG i c).Eval S (V S i r) 1:=a7.step (by simp[aG,aa,d])
lemma bo{k}{i:fj (k+1)}{c:a5 k}{S d g:a6 k}{r t1 t2}(o:S i=N::r)(h:c.Eval (V S i r) d t1)(j:(aG i c).Eval d g t2):(aG i c).Eval S g (t1+t2+2):=(((a7.step (P:=(aG i c).act) (by simp[aG,aa,o])).trans (bu (aG i c).act Sum.inr (Sum.inl dV) (λ _=>rfl) h)).trans j).mono (by omega)
def bz{k:ℕ}(i:fj (k+1)):a5 k:=ai i aP aP
lemma ba{k}(i:fj (k+1))(S:a6 k):(bz i).Eval S (V S i []) (2*(S i).length+1):=by
 generalize hl:S i=l;induction l generalizing S with
 | nil=>rw[<- hl,V,Function.update_eq_self];simpa[bz,hl] using aM hl
 | cons b r ih=>
  have c:=ih (V S i r) (by simp[V]);rw[V,eI] at c;cases b<;>[exact (bn hl (c9 _) c).mono (by simp;omega);exact (aE hl (c9 _) c).mono (by simp;omega)]
def aZ{k:ℕ}(c dst:fj (k+1)):a5 k:=ai c (ae dst dV) (ae dst N)
lemma aQ{k}(c dst:fj (k+1))(S:a6 k)(h:c≠dst:=by decide):(aZ c dst).Eval S (V (V S c []) dst (Y (S c)++S dst)) (3*(S c).length+1):=by
 generalize hl:S c=l;induction l generalizing S with
 | nil=>
  have d:V (V S c []) dst (Y ([]:fd)++S dst)=S:=by
   funext j;simp only[V,eH];split_ifs<;>simp_all
  rw[d];simpa[aZ] using aM hl
 | cons b r ih=>
  let g:=V (V S c r) dst (b::S dst);have i:=ih g (by simp[g,V,h]);have d:V (V g c []) dst (Y r++g dst)=V (V S c []) dst (Y (b::r)++S dst):=by
   funext j;simp only[g,V,eH];split_ifs<;>simp_all
  rw[d] at i;have o:(ae dst b).Eval (V S c r) g 1:=(by simpa[g,V,h.symm] using ao dst b (V S c r));cases b<;>[exact (bn hl o i).mono (by simp;omega);exact (aE hl o i).mono (by simp;omega)]
lemma cR{k}(S' S:a6 k){a b:fj (k+1)}{c d:fd}(h:∀ j,j≠a->j≠b->S' j=S j):V (V S' a c) b d=V (V S a c) b d:=by
 funext j;simp only[aK];split_ifs<;>simp_all
def af{k:ℕ}(c dst d:fj (k+1)):a5 k:=ai c aP (ae dst N++ae d N)++aZ d c
lemma ax{k}(d dst c:fj (k+1))(S:a6 k){v:ℕ}(x:S d=Z v)(y:S c=[])(E:d≠dst:=by decide)(h2:d≠c:=by decide)(h3:dst≠c:=by decide):(af d dst c).Eval S (V S dst (Z v++S dst)) (8*v+3):=by
 have o:∀ r (S:a6 k),S d=Z r->(ai d aP (ae dst N++ae c N)).Eval S (V (V (V S d []) dst (Z r++S dst)) c (Z r++S c)) (5*r+1):=by
  intro r;induction r with
  | zero=>
   intro S C;rw[show V (V (V S d []) dst (Z 0++S dst)) c (Z 0++S c)=S by
    funext j;simp only[V,eH,Z];split_ifs<;>simp_all]
   exact aM (by simpa[Z] using C)
  | succ r ih=>
   intro S C;let p:=V S d (Z r);let h:=V p dst (N::S dst);let i:=V h c (N::S c);have z:(ae dst N).Eval p h 1:=(by simpa[p,h,V,E.symm] using ao dst N p);have A:(ae c N).Eval h i 1:=(by simpa[h,p,i,V,h2.symm,h3.symm] using ao c N h);have g:=ih i (by simp[i,h,p,V,E,h2]);rw[show V (V (V i d []) dst (Z r++i dst)) c (Z r++i c)=V (V (V S d []) dst (Z (r+1)++S dst)) c (Z (r+1)++S c) by
    funext j;simp only[i,h,p,V,eH];split_ifs<;>simp_all[Z,en]] at g
   exact (aE (by simpa[Z,em] using C) (I z A) g).mono (by omega)
 let s:=V (V (V S d []) dst (Z v++S dst)) c (Z v++S c);have t:=aQ c d s h2.symm;have B:s c=Z v:=(by simp[s,y]);have w:V (V s c []) d (Y (s c)++s d)=V S dst (Z v++S dst):=by
  funext j;simp only[s,V,eH];split_ifs<;>simp_all[Z]
 rw[w,B,Z,eu] at t;exact (I (o v S x) t).mono (by omega)
def d3{k:ℕ}(a b dst c d:fj (k+1)):a5 k:=ai a aP (af b dst d++ae c N)++aZ c a
lemma ca{k}(a b dst c d:fj (k+1))(S:a6 k){u v:ℕ}(F:S a=Z u)(K:S b=Z v)(C:S c=[])(E:S d=[])(y:a≠b:=by decide)(had:a≠dst:=by decide)(hatA:a≠c:=by decide)(hatB:a≠d:=by decide)(hbd:b≠dst:=by decide)(hbtA:b≠c:=by decide)(hbtB:b≠d:=by decide)(hdtA:dst≠c:=by decide)(hdtB:dst≠d:=by decide)(htAB:c≠d:=by decide):(d3 a b dst c d).Eval S (V S dst (Z (u*v)++S dst)) (u*(8*v+10)+3):=by
 have p:∀(r:ℕ) (S:a6 k),S a=Z r->S b=Z v->S d=[]->(ai a aP (af b dst d++ae c N)).Eval S (V (V (V S a []) dst (Z (r*v)++S dst)) c (Z r++S c)) (r*(8*v+7)+1):=by
  intro r;induction r with
  | zero=>
   intro S ha' _ _;have s:V (V (V S a []) dst (Z (0*v)++S dst)) c (Z 0++S c)=S:=by
    funext j;simp only[V,eH,Z];split_ifs<;>simp_all
   rw[s];exact (aM (by simpa[Z] using ha')).mono (by omega)
  | succ r ih=>
   intro S ha' hb' htB';let g:=V S a (Z r);let i:=V g dst (Z v++S dst);let o:=V i c (N::S c);have z:(af b dst d).Eval g i (8*v+3):=(by simpa[g,i,V,had.symm] using ax b dst d g (by simp[g,V,y.symm,hb']) (by simp[g,V,hatB.symm,htB']) hbd hbtB hdtB);have A:(ae c N).Eval i o 1:=(by simpa[i,g,o,V,hatA.symm,hdtA.symm] using ao c N i);have h:=ih o (by simp[o,i,g,V,had,hatA]) (by simp[o,i,g,V,y.symm,hbd,hbtA,hb']) (by simp[o,i,g,V,hatB.symm,hdtB.symm,htAB.symm,htB']);have s:V (V (V o a []) dst (Z (r*v)++o dst)) c (Z r++o c)=V (V (V S a []) dst (Z ((r+1)*v)++S dst)) c (Z (r+1)++S c):=by
    funext j;simp only[o,i,g,aK];split_ifs <;>
     simp_all[Z,en,eF,eX]
    try rw[<- el,eo,eX]
   rw[s] at h;exact (aE (by simpa[Z,em] using ha') (I z A) h).mono (by ring_nf;omega)
 let t:=V (V (V S a []) dst (Z (u*v)++S dst)) c (Z u++S c);have w:=aQ c a t hatA.symm;have B:t c=Z u:=(by simp[t,C]);have x:V (V t c []) a (Y (t c)++t a)=V S dst (Z (u*v)++S dst):=by
  funext j;simp only[t,aK];split_ifs<;>simp_all[Z]
 rw[x,B,Z,eu] at w;exact (I (p u S F K E) w).mono (by ring_nf;omega)
def bH{k:ℕ}(code dst:fj (k+1)):a5 k:=aG code (ae dst N)
lemma bp{k}(code dst:fj (k+1))(S:a6 k)(v:ℕ)(c:fd)(g:S code=X v++c)(o:code≠dst:=by decide):(bH code dst).Eval S (V (V S code c) dst (Z v++S dst)) (3*v+1):=by
 induction v generalizing S with
 | zero=>
  have h:V (V S code c) dst (Z 0++S dst)=V S code c:=by
   funext j;simp only[V,eH,Z];split_ifs<;>simp_all
  rw[h];exact bf (by simpa[field] using g)
 | succ v ih=>
  let i:=V (V S code (X v++c)) dst (N::S dst);have p:(ae dst N).Eval (V S code (X v++c)) i 1:=(by simpa[i,V,o.symm] using ao dst N (V S code (X v++c)));have d:=ih i (by simp[i,V,o]);have h:V (V i code c) dst (Z v++i dst)=V (V S code c) dst (Z (v+1)++S dst):=by
   funext j;simp only[i,V,eH];split_ifs with h1 h2
   . simp[Z,en]
   . rfl
   . simp[h1,h2]
  rw[h] at d;exact (bo (by simpa[field,em] using g) p d).mono (by omega)
def cb{k:ℕ}(d c g:fj (k+1)):a5 k:=af d c g++ae c dV
lemma aW{k}(d c g:fj (k+1))(S:a6 k){v:ℕ}(h:S d=Z v)(i:S g=[])(p:d≠c:=by decide)(h2:d≠g:=by decide)(h3:c≠g:=by decide):(cb d c g).Eval S (V S c (Y (X v)++S c)) (8*v+5):=by unfold cb;have j:=ax d c g S h i p h2 h3;have o:=ao c dV (V S c (Z v++S c));simpa[V,eI,field,Z] using (I j o).mono (by omega)
def aX{k:ℕ}(dst:fj (k+1)):fd->a5 k
 | []=>aP | b::bs=>ae dst b++aX dst bs
lemma b0{k}(dst:fj (k+1))(w:fd)(S:a6 k):(aX dst w).Eval S (V S dst (Y w++S dst)) (2*w.length):=by
 induction w generalizing S with
 | nil=>simp[aX,V,Function.update_eq_self];exact c9 S | cons b g ih=>have c:=ih (V S dst (b::S dst));simp only[V,eJ,eI,<- el,<- List.reverse_cons] at c;have d:=I (ao dst b S) c;simpa[aX] using d.mono (by simp;omega)
def bK:OB->fd | none=>[dV,dV] | some false=>[N,dV] | some true=>[N,N]
def dn:OB->ff | none=>dV | some _=>N
def dp:OB->ff | none=>dV | some b=>b
@[simp] lemma dM(a:OB)(l:fd):dn a::dp a::l=bK a++l:=by rcases a with _ | (_ | _)<;>rfl
inductive dy (s:ℕ) where
 | r0 (q:fj (s+1)) | rF (q:fj (s+1)) | rT (q:fj (s+1)) | ee (q:fj (s+1)) (a:OB)
 | ed (q:fj (s+1)) (b:OB) | wR2 (q:fj (s+1)) (b:OB)
 | wL1 (q:fj (s+1)) (a:OB) | wL2 (q:fj (s+1)) (a:OB)
 | mL1 (q:fj (s+1)) (a:OB) | mL2 (q:fj (s+1)) (a:OB)
 | ea (q:fj (s+1)) | eb (q:fj (s+1)) | ec (q:fj (s+1))
 | hW1 (a:OB) | hW2 (a:OB) | simHalt
 deriving DecidableEq
instance {s:ℕ}:Fintype (dy s):=by
 classical
 let e:dy s ↪ (fj 6 × fj (s+1)) ⊕ (fj 7 × fj (s+1) × OB) ⊕ (fj 2 × OB) ⊕ Unit:=⟨fun
   | .r0 q=>.inl (0,q) | .rF q=>.inl (1,q) | .rT q=>.inl (2,q) | .ea q=>.inl (3,q) | .eb q=>.inl (4,q) | .ec q=>.inl (5,q) | .ee q a=>.inr (.inl (0,q,a)) | .ed q b=>.inr (.inl (1,q,b)) | .wR2 q b=>.inr (.inl (2,q,b)) | .wL1 q a=>.inr (.inl (3,q,a)) | .wL2 q a=>.inr (.inl (4,q,a)) | .mL1 q a=>.inr (.inl (5,q,a)) | .mL2 q a=>.inr (.inl (6,q,a)) | .hW1 a=>.inr (.inr (.inl (0,a))) | .hW2 a=>.inr (.inr (.inl (1,a))) | .simHalt=>.inr (.inr (.inr ())),
   λ a b h=>by cases a<;>cases b<;>simp_all⟩
 exact Fintype.ofInjective e e.2
def aA{k s:ℕ}(M:Machine s)(d c:fj (k+1)):a5 k where
 Q:=dy s;start:=.r0 0;eh:=.simHalt
 act
  | .r0 q=>.pop c (.ee q dW) (.rF q) (.rT q) | .rF q=>.pop c (.ee q dW) (.ee q dW) (.ee q dW) | .rT q=>.pop c (.ee q dW) (.ee q (D dV)) (.ee q (D N))
  | .ee q a=>match M q a with | none=>.eg (.hW1 a) | some (q',.write b)=>.eg (.ed q' b) | some (q',.move .right)=>.eg (.wL1 q' a) | some (q',.move .left)=>.eg (.mL1 q' a)
  | .ed q b=>.push c (dp b) (.wR2 q b) | .wR2 q b=>.push c (dn b) (.r0 q) | .wL1 q a=>.push d (dp a) (.wL2 q a) | .wL2 q a=>.push d (dn a) (.r0 q) | .mL1 q a=>.push c (dp a) (.mL2 q a) | .mL2 q a=>.push c (dn a) (.ea q) | .ea q=>.pop d (.ed q dW) (.eb q) (.ec q) | .eb q=>.pop d (.ed q dW) (.ed q dW) (.ed q dW) | .ec q=>.pop d (.ed q dW) (.ed q (D dV)) (.ed q (D N)) | .hW1 a=>.push c (dp a) (.hW2 a) | .hW2 a=>.push c (dn a) .simHalt | .simHalt=>.eh
 e9:=rfl
abbrev fC(l:fi OB):fd:=l.flatMap bK
lemma bS{k Q}{P:Q->ay k Q}{c:fj (k+1)}{q0 qF qT:Q}{qOut:OB->Q}(g:P q0=.pop c (qOut dW) qF qT)(h:P qF=.pop c (qOut dW) (qOut dW) (qOut dW))(i:P qT=.pop c (qOut dW) (qOut (D dV)) (qOut (D N)))(S:a6 k)(r:fi OB)(d:S c=fC r):∃ r',(G r).tail=G r'/\r'.length<=r.length/\ a7 P (q0,S) (qOut (G r).head,V S c (fC r')) 2:=by
 cases r with
 | nil=>
  refine ⟨[],by simp[G],f6,?_⟩
  rw[show V S c (fC [])=S by simp[fC,V,d]];exact (a7.step (by simp[aa,g,d,fC,G])).mono (by omega)
 | cons a r'=>
  refine ⟨r',by simp[G],by simp,?_⟩
  rcases a with _ | (_ | _)<;>exact ⟨2,f6,by
   rw[eK,eK,Function.iterate_zero_apply];simp[aa,g,h,i,d,fC,bK,V,eI,G]⟩
lemma bq{k s:ℕ}(M:Machine s){g c:fj (k+1)}(i:g≠c):∀ steps (c1_ o:Cfg OB (fj (s+1))) (S:a6 k) (t z:fi OB),(aU M)^[steps] (D c1_)=D o->c1_.Tape.left=G t->c1_.Tape.right₀=G z->S g=fC t->S c=fC z->∃ l2 r2,o.Tape.left=G l2/\o.Tape.right₀=G r2/\l2.length+r2.length<=t.length+z.length+2*steps/\ a7 (aA M g c).act (.r0 c1_.q,S) (.r0 o.q,V (V S g (fC l2)) c (fC r2)) (10*steps)
 | 0,c1_,o,S,t,z,he,hl,hr,hSL,hSR=>by
  simp at he;subst he;refine ⟨t,z,hl,hr,by omega,?_⟩
  rw[show V (V S g (fC t)) c (fC z)=S by funext j;simp only[aK];split_ifs<;>simp_all]
  exact a7.refl _ _
 | steps+1,c1_,o,S,t,z,he,hl,hr,hSL,hSR=>by
  rw[eK] at he;cases R : step M c1_ with
  | none=>
   simp only[aU,f1,R] at he;have hn:(aU M)^[steps] dW=dW:=aS (step M) steps;rw[hn] at he;cases he
  | some h0=>
   simp only[aU,f1,R] at he;rcases c1_ with ⟨q,T⟩;dsimp only at hl hr
   have p:T.head=(G z).head:=(by rw[<- hr];simp[right₀]);have h:T.right=(G z).tail:=(by rw[<- hr];simp[right₀]);simp only[step,Option.map_eq_some_iff] at R;rcases R with ⟨⟨q',act⟩,hM,rfl⟩;rw[p] at hM
   rcases bS (P:=(aA M g c).act) (q0:=.r0 q) (qF:=.rF q) (qT:=.rT q) (qOut:=.ee q) rfl rfl rfl S z hSR with ⟨r',hrt,hr'len,hpop⟩
   let x:=V S c (fC r');let a:=(G z).head;have C:x g=fC t:=(by simp[x,i,hSL]);cases act with
   | write b=>
    have E:a7 (aA M g c).act (.ee q a,x) (.r0 q',V S c (fC (b::r'))) 3:=⟨3,f6,by rw[d2];simp only[f1,aa,aA,a,hM];simp[aa,aA,x,fC,V,eI]⟩;rcases bq M i steps ⟨q',T.write b⟩ o (V S c (fC (b::r'))) t (b::r') he (by simpa[write] using hl) (by simp[write,right₀,h,hrt,G]) (by simp[i,hSL]) (by simp) with ⟨l2,r2,hl2_,hr2_,hlen2,hrest⟩
    rw[cR (V S c _) S λ j _ L=>by simp[L]] at hrest;exact ⟨l2,r2,hl2_,hr2_,by simp at hlen2;omega,((hpop.trans E).trans hrest).mono (by omega)⟩
   | move d=>
    cases d with
    | right=>
     have E:a7 (aA M g c).act (.ee q a,x) (.r0 q',V x g (fC (a::t))) 3:=⟨3,f6,by rw[d2];simp only[f1,aa,aA,a,hM];simp[aa,aA,a,C,fC,V,eI]⟩;let w:=V x g (fC (a::t));have F:(T.move .right).right₀=G r':=(by simp only[move,right₀,cons_head_tail,h,hrt]);rcases bq M i steps ⟨q',T.move .right⟩ o w (a::t) r' he (by simp[move,hl,p,a,G]) F (by simp[w]) (by simp[w,x,i.symm]) with ⟨l2,r2,hl2_,hr2_,hlen2,hrest⟩
     rw[cR w S λ j U L=>by simp[w,x,U,L]] at hrest;exact ⟨l2,r2,hl2_,hr2_,by simp at hlen2;omega,((hpop.trans E).trans hrest).mono (by omega)⟩
    | left=>
     let w:=V S c (fC (a::r'));have E:a7 (aA M g c).act (.ee q a,x) (.ea q',w) 3:=⟨3,f6,by rw[d2];simp only[f1,aa,aA,a,hM];simp[aa,aA,a,x,w,fC,V,eI]⟩;rcases bS (P:=(aA M g c).act) (q0:=.ea q') (qF:=.eb q') (qT:=.ec q') (qOut:=.ed q') rfl rfl rfl w t (by simp[w,i,hSL]) with ⟨l',hlt,hl'len,hpL⟩
     let y:=(G t).head;let K:=V w g (fC l');let B:=V K c (fC (y::a::r'));have h4:a7 (aA M g c).act (.ed q' y,K) (.r0 q',B) 2:=⟨2,f6,by rw[dj];simp[aa,aA,K,w,B,fC,V,i.symm,eI]⟩;have A:(T.move .left).right₀=G (y::a::r'):=(by simp only[move,right₀,hl,y,G,<- cons_mk];congr 1;rw[show ListBlank.mk r'=T.right from hrt.symm.trans h.symm,show a=T.head from p.symm]);rcases bq M i steps ⟨q',T.move .left⟩ o B l' (y::a::r') he (by simp[move,hl,hlt,G]) A (by simp[B,K,i]) (by simp[B]) with ⟨l2,r2,hl2_,hr2_,hlen2,hrest⟩
     rw[cR B S λ j U L=>by simp[B,K,w,U,L]] at hrest;exact ⟨l2,r2,hl2_,hr2_,by simp at hlen2;omega,(((hpop.trans E).trans hpL).trans (h4.trans hrest)).mono (by omega)⟩
def cz{k:ℕ}(c d:fj (k+1)):a5 k:=aG c (aO c aP (ae d dV) (ae d N))
lemma cD{k}(c d:fj (k+1))(S:a6 k)(h:fd)(m:ℕ)(w:S c=fC (h.map D++replicate m dW))(t:c≠d:=by decide):∃ r',(cz c d).Eval S (V (V S c r') d (Y h++S d)) (5*h.length+1):=by
 induction h generalizing S with
 | nil=>
  cases m with
  | zero=>
   refine ⟨[],?_⟩
   rw[show V (V S c []) d (Y ([]:fd)++S d)=S by funext j;simp only[aK];split_ifs<;>simp_all[fC]]
   exact cQ (by simpa[fC] using w)
  | succ m=>
   refine ⟨dV::fC (replicate m dW),?_⟩
   rw[show V (V S c (dV::fC (replicate m dW))) d (Y ([]:fd)++S d)=V S c (dV::fC (replicate m dW)) by funext j;simp only[aK];split_ifs<;>simp_all]
   exact bf (by simpa[fC,em,bK] using w)
 | cons b h ih=>
  let g:=fC (h.map D++replicate m dW);have hR':S c=N::b::g:=by cases b<;>simpa[g,fC,bK] using w
  let s:=V S c (b::g);let o:=V (V S c g) d (b::S d);have p:(aO c aP (ae d dV) (ae d N)).Eval s o 3:=by
   have x:(ae d b).Eval (V s c g) o 1:=(by simpa[s,o,V,eI,t.symm] using ao d b (V s c g));cases b<;>[exact bm (by simp[s]) x;exact bw (by simp[s]) x]
  rcases ih o (by simp[o,t,g]) with ⟨r',i⟩
  rw[show V (V o c r') d (Y h++o d)=V (V S c r') d (Y (b::h)++S d) by
   funext j;simp only[o,aK];split_ifs<;>simp_all] at i
  exact ⟨r',(bo hR' p i).mono (by simp;omega)⟩
def dh{k s:ℕ}(M:Machine s)(i h d g c:fj (k+1)):a5 k:=af i c h++(ai c aP (ae d N++ae d N)++(aA M h d++(cz d c++aZ c g)))
lemma d8{k s:ℕ}(M:Machine s)(p i d g c:fj (k+1))(S:a6 k){n h3:ℕ}{w:fd}(hN:S p=Z n)(hL:S i=[])(hR:S d=[])(hC:S g=[])(hT:S c=[])(h9:OutputsWithin M (Z n) w h3)(a3:p≠i:=by decide)(hNR:p≠d:=by decide)(hNC:p≠g:=by decide)(hNT:p≠c:=by decide)(hLR:i≠d:=by decide)(hLC:i≠g:=by decide)(hLT:i≠c:=by decide)(hRC:d≠g:=by decide)(hRT:d≠c:=by decide)(hCT:g≠c:=by decide):∃ S',(dh M p i d g c).Eval S S' (30*(n+h3)+30)/\ S' g=w/\∀ j,j≠i->j≠d->j≠g->S' j=S j:=by
 rcases h9 with ⟨z,⟨⟨⟨st,a1⟩,hle⟩⟩,hhalt,hzout⟩
 have q1:(af p c i).Eval S (V S c (Z n)) (8*n+3):=(by simpa[hT] using ax p c i S hN hL hNT a3 hLT.symm);have y:∀ r (o:a6 k),o c=Z r->(ai c aP (ae d N++ae d N)).Eval o (V (V o c []) d (Z (2*r)++o d)) (5*r+1):=by
  intro r;induction r with
  | zero=>
   intro o h0;rw[show V (V o c []) d (Z 0++o d)=o by funext j;simp only[aK,Z];split_ifs<;>simp_all]
   exact aM (by simpa[Z] using h0)
  | succ r ih=>
   intro o hr;let B:=V o c (Z r);let x:=V B d (N::o d);let A:=V B d (N::N::o d);have q2:(ae d N).Eval B x 1:=(by simpa[B,x,hRT] using ao d N B);have q3:(ae d N).Eval x A 1:=(by simpa[x,A] using ao d N x);have F:=ih A (by simp[A,B,hRT.symm]);rw[show V (V A c []) d (Z (2*r)++A d)=V (V o c []) d (Z (2*(r+1))++o d) by
    funext j;simp only[A,B,aK];split_ifs with h1 h2
    . simp[Z,show 2*(r+1)=2*r+2 by omega,List.replicate_add]
    . rfl
    . simp[h1,h2]] at F
   exact (aE (by simpa[Z,em] using hr) (I q2 q3) F).mono (by omega)
 let B:=V S c (Z n);let x:=V S d (fC (replicate n (D N)));have C:∀ t,Z (2*t)=fC (replicate t (D N)):=by
  intro t;induction t with | zero=>rfl | succ t ih=>
   simp only[Z,fC,bK];rw[show 2*(t+1)=2+2*t by omega,List.replicate_add];exact f7 (replicate 2 N++·) ih
 have q4:(ai c aP (ae d N++ae d N)).Eval B x (5*n+1):=by
  have h:=y n B (by simp[B])
  rwa[show V (V B c []) d (Z (2*n)++B d)=x by
   funext j;simp only[x,B,aK];split_ifs<;>simp_all[C n]] at h
 rcases bq M hLR st (init ((Z n).map D)) z x [] (replicate n (D N)) a1 (by simp[init,mk₁,mk₂,G]) (by simp[init,mk₁,mk₂,Z,G]) (by simp[x,fC,hLR,hL]) (by simp[x]) with ⟨l2,r2,hl2_,hr2_,hlen2,hsim⟩
 let A:=V (V x i (fC l2)) d (fC r2);rcases bS (P:=(aA M i d).act) (q0:=.r0 z.q) (qF:=.rF z.q) (qT:=.rT z.q) (qOut:=.ee z.q) rfl rfl rfl A r2 (by simp[A]) with ⟨r2',hrt2,hr2'len,hpop_z⟩
 have K:M z.q (G r2).head=dW:=(by simp only[step,Option.map_eq_none_iff] at hhalt;rwa[show z.Tape.head=(G r2).head by rw[<- hr2_];simp[right₀]] at hhalt);let az:=(G r2).head;let L:=V A d (fC (az::r2'));have q5:a7 (aA M i d).act (.ee z.q az,V A d (fC r2')) (.simHalt,L) 3:=⟨3,f6,by rw[d2];simp only[f1,aa,aA,az,K];simp[aa,aA,az,L,fC,V,eI]⟩;have q6:(aA M i d).Eval x L (10*st+5):=((hsim.trans hpop_z).trans q5).mono (by omega);have h4:G (az::r2')=G (w.map D):=(by change ListBlank.mk (az::r2')=G (w.map D);rw[<- cons_mk,show ListBlank.mk r2'=(G r2).tail from hrt2.symm,show ListBlank.cons az (G r2).tail=G r2 from cons_head_tail _,<- hr2_,hzout]);rcases cP h4 with ⟨m,U⟩
 have h7:w.length<=n+2*st+1:=by have h1:=f7 List.length U;simp at h1 hlen2;omega
 rcases cD d c L w m (by simp[L,U]) hRT with ⟨h6,a2⟩
 let R:=V (V L d h6) c (Y w++L c);have h5:L c=[]:=(by simp[L,A,x,hRT.symm,hLT.symm,hT]);have q7:=aQ c g R hCT.symm;let S6:=V (V R c []) g (Y (R c)++R g);have E:(R c).length=w.length:=(by simp[R,h5]);have h8:=I q1 (I q4 (I q6 (I a2 q7)));dsimp only at hle;refine ⟨S6,h8.mono (by rw[E];omega),?_,?_⟩
 . have q8:R g=[]:=(by simp[R,L,A,x,hCT,hRC.symm,hLC.symm,hC]);have q9:R c=(Y w):=(by simp[R,h5]);simp[S6,q8,q9]
 . intro j hL' hR' hC';by_cases hT' : j=c
   . subst hT';simp[S6,hCT.symm,hT]
   . simp[S6,R,L,A,x,hL',hR',hC',hT']
abbrev bA(n:ℕ)(h:n<19:=by decide):fj 19:=⟨n,h⟩
abbrev rN:fj 19:=0
abbrev cL:fj 19:=1
abbrev dq:=bA 2
abbrev am:=bA 3
abbrev aq:=bA 4
abbrev rA:=bA 5
abbrev rQ:=bA 6
abbrev rL:=bA 7
abbrev rW:=bA 8
abbrev rM:=bA 9
abbrev bF:=bA 10
abbrev aB:=bA 11
abbrev aw:=bA 12
abbrev ab:=bA 13
abbrev au:=bA 14
abbrev J:=bA 15
abbrev bh:=bA 16
abbrev O:=bA 17
abbrev bD:=bA 18
@[simp] lemma bT(S:a6 18)(a:fj 19)(b:fd)(x:fj 19):V S a b x=if x=a then b else S x:=aK S a b x
@[simp] lemma dR{a h}:((⟨a,h⟩:fj 19)=0)<->a=0:=by simp[Fin.ext_iff]
@[simp] lemma dS{a h}:((0:fj 19)=⟨a,h⟩)<->0=a:=by simp[Fin.ext_iff]
@[simp] lemma dT{a h}:((⟨a,h⟩:fj 19)=1)<->a=1:=by simp[Fin.ext_iff]
@[simp] lemma dU{a h}:((1:fj 19)=⟨a,h⟩)<->1=a:=by simp[Fin.ext_iff]
lemma aL{h i:a5 18}{S:a6 18}{c j:fd}{t1 t2}(d:h.Eval S (V S O (Y c++S O)) t1)(g:i.Eval (V S O (Y c++S O)) (V (V S O (Y c++S O)) O (Y j++(V S O (Y c++S O) O))) t2):(h++i).Eval S (V S O (Y (c++j)++S O)) (t1+1+t2):=by simpa[V,eI] using I d g
lemma bN(S:a6 18):(ae O dV).Eval S (V S O (Y (X 0)++S O)) 1:=by simpa[field] using ao O dV S
lemma bI(r:fj 19)(S:a6 18){u:ℕ}(d:S r=Z u)(c:S J=[])(g:r≠O:=by decide)(h2:r≠J:=by decide):(af r O J).Eval S (V S O (Y (Z u)++S O)) (8*u+3):=by simpa[Z] using ax r O J S d c g h2 (by decide)
def cv(r:fj 19):a5 18:=cb r O J
def c5(a b:fj 19):a5 18:=af a O J++(af b O J++ae O dV)
def cr(r:fj 19):a5 18:=af r O J++aX O [N,dV]
def cM:a5 18:=ae ab N++cv ab
def d9:a5 18:=af rM O J++(af rM O J++af rM O J)
lemma bO(a b:fj 19)(S:a6 18){u v:ℕ}(h:S a=Z u)(i:S b=Z v)(c:S J=[])(d:a≠O:=by decide)(ha2:a≠J:=by decide)(hb1:b≠O:=by decide)(hb2:b≠J:=by decide):(c5 a b).Eval S (V S O (Y (X (u+v))++S O)) (8*(u+v)+9):=by have g:=aL (bI a S h c d ha2) (aL (bI b _ (u:=v) (by simp[hb1,i]) (by simp[c]) hb1 hb2) (bN _));simpa[c5,field,Z,eX] using g.mono (by omega)
lemma cS(r:fj 19)(S:a6 18){u:ℕ}(h:S r=Z u)(c:S J=[])(d:r≠O:=by decide)(hr2:r≠J:=by decide):(cr r).Eval S (V S O (Y (X (u+1))++S O)) (8*u+8):=by have g:=aL (bI r S h c d hr2) (b0 O [N,dV] _);simpa[cr,field,Z,en] using g.mono (by simp)
lemma cc(S:a6 18){v:ℕ}(d:S ab=Z v)(h:S J=[]):cM.Eval S (V (V S ab (Z (v+1))) O (Y (X (v+1))++S O)) (8*v+15):=by have i:=ao ab N S;let g:=V S ab (N::S ab);have c:g=V S ab (Z (v+1)):=(by simp[g,d,Z,em]);have j:=aW ab O J g (v:=v+1) (by rw[c];simp) (by simp[g,h]);simpa[cM,cv,c] using (I i j).mono (by omega)
lemma cB(S:a6 18){m:ℕ}(d:S rM=Z m)(c:S J=[]):d9.Eval S (V S O (Y (Z (3*m))++S O)) (24*m+11):=by have g:=aL (bI rM S d c) (aL (bI rM _ (u:=m) (by simp[d]) (by simp[c])) (bI rM _ (u:=m) (by simp[d]) (by simp[c])));rw[show Z m++(Z m++Z m)=Z (3*m) by simp[Z,show 3*m=m+(m+m) by omega]] at g;exact g.mono (by omega)
def cw:ℕ->a5 18
 | 0=>ae au N | j+1=>cw j++(d3 au ab bh J cL++(bz au++aZ bh au))
def cY(c k:ℕ):a5 18:=af rN ab J++(aX ab (Z (2*c+1))++(cw (k+1)++(aZ au rM++bz ab)))
def bx:a5 18:=(af bF O J++(d9++aX O [N,dV]))++((af rN O J++(af bF O J++(d9++ae O dV)))++((af rN aw J++(af rL aw J++aX aw [N,N,N]))++(d3 rM aw O J bh++(ae O dV++bz aw))))
def d4(c:a5 18):a5 18:=af rN aB J++(af rM aw J++(ai aw aP (c++af rW aB J)++bz aB))
def br:a5 18:=ai au aP ((aX O (X 3)++(cv ab++c5 aB ab))++ae ab N)
def dd:a5 18:=d4 (af rN au J++(br++bz ab))
def aN:a5 18:=af aB O J++(aG am (ae aq N++ae O N)++(ae aq dV++ae O dV))
def ct(b:ff):a5 18:=ae aq b++ae O b
def b3:a5 18:=ai am (ct dV++(aN++(aN++aN))) (ct N++aO am aP (ct dV++aN) (ct N++aO am aP (ct dV++aN) (ct N++aO am aP (ct dV++(aN++aN)) aP)))
def de:a5 18:=d4 (b3++aZ aq am)
def cT:a5 18:=(ae O dV++(cv ab++cv ab))++(cM++((ae O dV++(c5 aB rQ++(c5 aB rQ++cr ab)))++((ae O dV++cv ab)++(cM++cM))))
def dD:a5 18:=af rN ab J++(af bF ab J++d4 cT)
def dk{s:ℕ}(M:Machine s)(c k:ℕ):a5 18:=(cY c k++(dh M rN cL dq am J++(bH am rA++(bH am rQ++(bH am rL++(af rN rW J++(af rA rW J++(d3 rM rW bF J bh++(bx++(dd++(de++dD)))))))))))++aZ O bD
lemma da(k:ℕ)(S:a6 18)(v:ℕ)(d:S ab=Z v)(g:S au=[])(p:S J=[])(r:S bh=[])(s:S cL=[]):(cw k).Eval S (V S au (Z (v^k))) ((k+1)*(25*(v+1)^(k+1)+20)):=by
 induction k generalizing S with
 | zero=>have t:1<=(0+1)*(25*(v+1)^(0+1)+20):=(by omega);simpa[cw,g,Z,List.replicate_one] using (ao au N S).mono t
 | succ j ih=>
  have z:=ih S d g p r s;let c:=V S au (Z (v^j));have A:=ca au ab bh J cL c (u:=v^j) (v:=v) (by simp[c]) (by simp[c,d]) (by simp[c,p]) (by simp[c,s]);let o:=V c bh (Z (v^j*v)++c bh);let h:=V o au [];have y:=aQ bh au h;rw[show V (V h bh []) au (Y (h bh)++h au)=V S au (Z (v^(j+1))) by
   funext i;simp only[h,o,c,V,eH];split_ifs<;>simp_all[Z,Nat.pow_succ]] at y
  have w:(o au).length=v^j:=(by simp[o,c,V,Z]);have x:(h bh).length=v^j*v:=(by simp[h,o,c,V,Z,r]);refine (I z (I A (I (ba au o) y))).mono ?_;rw[w,x]
  have B:v^j<=(v+1)^(j+1):=f5 (f0 (eP v) j) (eZ (eQ v) (eP j));have C:v^j*v<=(v+1)^(j+2):=(by rw[<- Nat.pow_succ];exact f5 (f0 (eP v) _) (eZ (eQ v) (eP _)));have E:(v+1)^(j+1)<=(v+1)^(j+2):=eZ (eQ v) (eP _);have:(j+1)*(25*(v+1)^(j+1)+20)<=(j+1)*(25*(v+1)^(j+2)+20):=eS _ (by omega);nlinarith
lemma cU(c k n:ℕ):(cY c k).Eval (ak 18 n) (V (ak 18 n) rM (Z (be c k n))) ((k+3)*(30*(n+2*c+2)^(k+2)+30)):=by
 let d:=ak 18 n;have g:∀ i:fj 19,i≠rN->d i=[]:=λ i E=>(by simp[d,ak,show i.val≠0 from λ h=>E (Fin.ext h)]);have A:=ax rN ab J d (v:=n) (by simp[d,ak,Z]) (g J (by decide));let j:=V d ab (Z n++d ab);let o:=V j ab (Y (Z (2*c+1))++j ab);have p:o ab=Z (n+2*c+1):=(by simp[o,j,V,g ab (by decide),Z,show 2*c+1+n=n+2*c+1 by omega]);have B:=da (k+1) o (n+2*c+1) p (by simp[o,j,V,g au (by decide)]) (by simp[o,j,V,g J (by decide)]) (by simp[o,j,V,g bh (by decide)]) (by simp[o,j,V,g cL (by decide)]);let r:=V o au (Z (be c k n));have C:=aQ au rM r;let s:=V (V r au []) rM (Y (r au)++r rM);have x:=ba ab s;rw[show V s ab []=V d rM (Z (be c k n)) by
  funext i;simp only[s,r,o,j,V,eH];split_ifs<;>simp_all[g rM (by decide),g au (by decide),g ab (by decide),Z]] at x
 refine (I A (I (b0 ab (Z (2*c+1)) j) (I B (I C x)))).mono ?_
 have t:(r au).length=be c k n:=(by simp[r,V,Z]);have w:(s ab).length=n+2*c+1:=(by simp[s,r,V,p,Z]);rw[t,w];simp only[Z,eu];have y:be c k n<=(n+2*c+2)^(k+2):=f5 (f0 (by omega) _) (eZ (by omega) (eP _));have z:n+2*c+2<=(n+2*c+2)^(k+2):=(by simpa using eD (by omega:k+2≠0) (n+2*c+2));rw[show n+2*c+1+1=n+2*c+2 by omega,show k+1+1=k+2 by omega];nlinarith
lemma cE(S:a6 18){n L w m:ℕ}(hN:S rN=Z n)(hL:S rL=Z L)(K:S rM=Z m)(z:S bF=Z (m*w))(p:S aw=[])(d:S J=[])(M:S bh=[]):bx.Eval S (V S O ((Y (X (m*w+(3*m+1))++X (n+m*w+3*m)++X (m*n+m*L+3*m)))++S O)) (m*(8*(n+L)+16*w+90)+20*(n+L)+80):=by
 have R:=aL (bI bF S z d) (aL (cB _ (m:=m) (by simp[K]) (by simp[d])) (b0 O [N,dV] _));rw[show (Y (Z (m*w)++(Z (3*m)++[N,dV])))=(Y (field (m*w+(3*m+1)))) by
  simp[field,Z,show m*w+(3*m+1)=3*m+m*w+1 by omega,en]] at R
 let c:=V S O ((Y (X (m*w+(3*m+1))))++S O);have U:=aL (bI rN c (u:=n) (by simp[c,hN]) (by simp[c,d])) (aL (bI bF _ (u:=m*w) (by simp[c,z]) (by simp[c,d])) (aL (cB _ (m:=m) (by simp[c,K]) (by simp[c,d])) (bN _)));rw[show (Y (Z n++(Z (m*w)++(Z (3*m)++field 0))))=(Y (field (n+m*w+3*m))) by
  simp[field,Z,show 3*m+m*w+n=n+m*w+3*m by omega]] at U
 let g:=V c O (Y (X (n+m*w+3*m))++c O);have A:=ax rN aw J g (v:=n) (by simp[g,c,hN]) (by simp[g,c,d]);let h:=V g aw (Z n++g aw);have B:=ax rL aw J h (v:=L) (by simp[h,g,c,hL]) (by simp[h,g,c,d]);let k:=V h aw (Z L++h aw);have C:=b0 aw [N,N,N] k;let i:=V k aw ([N,N,N].reverse++k aw);have o:i aw=Z (n+L+3):=(by rw[show i aw=Z 3++(Z L++Z n) by simp[i,k,h,g,c,p,show [N,N,N].reverse=Z 3 from rfl]];simp only[Z,eo];congr 1;omega);have E:=ca rM aw O J bh i (u:=m) (v:=n+L+3) (by simp[i,k,h,g,c,K]) o (by simp[i,k,h,g,c,d]) (by simp[i,k,h,g,c,M]);let r:=V i O (Z (m*(n+L+3))++i O);have F:=ao O dV r;let s:=V r O (dV::r O);have t:=ba aw s;rw[show V s aw []=V g O (Y (field (m*n+m*L+3*m))++g O) by
  funext j;simp only[s,r,i,k,h,bT];split_ifs <;>
   simp_all[g,c,p,field,Z,show m*(n+L+3)=m*n+m*L+3*m by ring]] at t
 have x:(s aw).length=n+L+3:=(by simp[s,r,o,Z]);have y:=aL R (aL U (I (I A (I B C)) (I E (I F t))));simpa[bx] using y.mono (by rw[x];simp;nlinarith)
lemma cd(k:a5 18)(h:ℕ->a6 18->Prop)(f:ℕ->fd)(n m w B:ℕ)(S:a6 18)(K:h 0 S)(hN:S rN=Z n)(hM:S rM=Z m)(hW:S rW=Z w)(h8:S aB=[])(h9:S aw=[])(L:S J=[])(c:∀ r T v,h r T->h r (V T aB v)/\h r (V T aw v)/\h r (V T O v))(M:∀ r< m,∀ T:a6 18,h r T->T aB=Z (n+r*w)->T rW=Z w->T J=[]->∃ T',k.Eval T T' B/\h (r+1) T'/\T' O=Y (f r)++T O/\ (T' aw=T aw/\T' aB=T aB/\T' rW=T rW/\T' J=[]/\T' bD=T bD)):∃ S',(d4 k).Eval S S' (m*(B+8*w+7)+10*(n+m+m*w)+20)/\ h m S'/\S' O=Y ((List.range m).flatMap f)++S O/\S' aB=[]/\S' aw=[]/\S' bD=S bD:=by
 have h1:=ax rN aB J S hN L;let i:=V S aB (Z n++S aB);have h2:=ax rM aw J i (v:=m) (by simp[i,hM]) (by simp[i,L]);let z:=V i aw (Z m++i aw);have A:∀ g r (_:r+g=m) (T:a6 18),h r T->T aw=Z g->T aB=Z (n+r*w)->T rW=Z w->T J=[]->∃ T',(ai aw aP (k++af rW aB J)).Eval T T' (g*(B+8*w+6)+1)/\ h (r+g) T'/\T' O=Y ((List.range g).flatMap λ d=>f (r+d))++T O/\ T' aw=[]/\T' aB=Z (n+(r+g)*w)/\T' bD=T bD:=by
  intro g;induction g with
  | zero=>intro r _ T hI hC hO _ _;exact ⟨T,(aM (by simpa[Z] using hC)).mono (by omega),by simpa using hI,by simp,by simpa[Z] using hC,by simpa using hO,rfl⟩
  | succ g ih=>
   intro r q6 T hI hC hO hW' hT1';let j:=V T aw (Z g);have q1:h r j:=(c r T _ hI).2.1;rcases M r (by omega) j q1 (by simp[j,hO]) (by simp[j,hW']) (by simp[j,hT1']) with
    ⟨T2,q4,q5,C,h0,h5,x,y,p⟩
   have q2:=ax rW aB J T2 (v:=w) (by rw[x];simp[j,hW']) y;let t:=V T2 aB (Z w++T2 aB);have R:t aB=Z (n+(r+1)*w):=(by simp[t,h5,j,hO,Z,eF,show w+(n+r*w)=n+(r*w+w) by omega]);rcases ih (r+1) (by omega) t (c (r+1) T2 _ q5).1 (by simp[t,h0,j]) R (by simp[t,x,j,hW']) (by simp[t,y]) with
    ⟨T',E,hI',F,h6,h7,s⟩
   have o:(List.range (g+1)).flatMap (λ d=>f (r+d))=f r++(List.range g).flatMap (λ d=>f (r+1+d)):=(by rw[List.range_succ_eq_map,ep,er];congr 1;exact ew λ d _=>by simp[eY,eX 1 d]);refine ⟨T',(aE (by simpa[Z,em] using hC) (I q4 q2) E).mono (by nlinarith),by simpa[eY,eX 1 g] using hI',by rw[F,o];simp[t,C,j],h6,by simpa[eY,eX 1 g] using h7,by rw[s];simp[t,p,j]⟩
 rcases A m 0 (by omega) z (c 0 i _ (c 0 S _ K).1).2.1 (by simp[z,i,h9]) (by simp[z,i,h8]) (by simp[z,i,hW]) (by simp[z,i,L]) with ⟨S3,h3,hI3,h3or,h3c,h3o,h3out⟩
 have h4:=ba aB S3;let U:=V S3 aB [];have q3:(S3 aB).length=n+m*w:=(by simp[h3o,Z]);refine ⟨U,(I h1 (I h2 (I h3 h4))).mono (by rw[q3];nlinarith),(c m S3 _ (by simpa using hI3)).1,by simpa[U,z,i] using h3or,by simp[U],by simp[U,h3c],by simp[U,h3out,z,i]⟩
lemma cx(S:a6 18)(g i c:ℕ)(t:S au=Z c)(k:S ab=Z i)(w:S aB=Z g)(x:S J=[]):br.Eval S (V (V (V S au []) ab (Z (i+c))) O ((Y ((List.range c).flatMap λ d=>X 3++X (i+d)++X (g+(i+d))))++S O)) (c*(16*(g+i+c)+45)+1):=by
 induction c generalizing S i with
 | zero=>
  simp only[List.range_zero,List.flatMap_nil];rw[show V (V (V S au []) ab (Z (i+0))) O (Y ([]:fd)++S O)=S by
   funext j;simp only[bT];split_ifs<;>simp_all[Z]]
  simpa[br] using aM (by simpa[Z] using t)
 | succ c ih=>
  let h:=V S au (Z c);have z:=aL (b0 O (X 3) h) (aL (aW ab O J _ (v:=i) (by simp[h,k]) (by simp[h,x])) (bO aB ab _ (u:=g) (v:=i) (by simp[h,w]) (by simp[h,k]) (by simp[h,x])));let y:=X 3++(X i++X (g+i));let o:=V h O (Y y++h O);let p:=V o ab (N::o ab);have r:=ih p (i+1) (by simp[p,o,h]) (by simp[p,o,h,k,Z,em]) (by simp[p,o,h,w]) (by simp[p,o,h,x]);have s:(List.range (c+1)).flatMap (λ d=>X 3++X (i+d)++X (g+(i+d)))=y++(List.range c).flatMap (λ d=>X 3++X (i+1+d)++X (g+(i+1+d))):=(by rw[List.range_succ_eq_map,ep,er];simp only[y,el,Nat.add_zero];congr 3;exact ew λ d _=>by simp[eY,eX 1 d]);rw[show V (V (V p au []) ab (Z (i+1+c))) O ((Y ((List.range c).flatMap λ d=>field 3++field (i+1+d)++field (g+(i+1+d))))++p O)=V (V (V S au []) ab (Z (i+(c+1)))) O ((Y ((List.range (c+1)).flatMap λ d=>field 3++field (i+d)++field (g+(i+d))))++S O) by
   rw[s];funext j;by_cases A : j=O;· subst A;simp[p,o,h,y]
   by_cases B : j=ab;· subst B;simp[p,o,h,k,Z,show i+1+c=i+(c+1) by omega]
   by_cases C : j=au;· subst C;simp[p,o,h]
   simp[p,o,h,A,B,C]] at r
  have:c*(16*(g+(i+1)+c)+45)=c*(16*(g+i+(c+1))+45):=(by ring);exact (aE (by simpa[Z,em] using t) (I z (ao ab N o)) r).mono (by simp[field];nlinarith)
def ah(S:a6 18)(c d g:fd):a6 18:=V (V (V S am c) aq d) O g
lemma bi{d g:a6 18}(h:d O=g O)(i:d aq=g aq)(k:d am=g am)(o:∀ j,j≠O->j≠aq->j≠am->d j=g j):d=g:=by
 funext j;by_cases a : j=O;· exact a ▸ h
 by_cases b : j=aq;· exact b ▸ i
 by_cases c : j=am;· exact c ▸ k
 exact o j a b c
lemma cF(S:a6 18)(i u:ℕ)(g:fd)(x:S am=X u++g)(z:S aB=Z i)(E:S J=[]):aN.Eval S (ah S g (Y (X u)++S aq) (Y (X (i+u))++S O)) (8*i+7*u+14):=by
 have F:=ax aB O J S z E;let p:=V S O (Z i++S O);have s:∀(v:ℕ) (d:a6 18),d am=X v++g->(aG am (ae aq N++ae O N)).Eval d (ah d g (Z v++d aq) (Z v++d O)) (5*v+1):=by
  intro v;induction v with
  | zero=>
   intro d C;rw[show ah d g (Z 0++d aq) (Z 0++d O)=V d am g from
    bi (by simp[ah,Z]) (by simp[ah,Z]) (by simp[ah]) (λ j a b c=>by simp[ah,a,b,c])]
   exact bf (by simpa[field] using C)
  | succ v ih=>
   intro d C;let r:=V d am (X v++g);let k:=V r aq (N::d aq);let o:=V k O (N::d O);have A:(ae aq N).Eval r k 1:=(by simpa[r,k] using ao aq N r);have B:(ae O N).Eval k o 1:=(by simpa[k,r,o] using ao O N k);have h:=ih o (by simp[o,k,r]);rw[show ah o g (Z v++o aq) (Z v++o O)=ah d g (Z (v+1)++d aq) (Z (v+1)++d O) from bi (by simp[ah,o,k,r,Z,en])
     (by simp[ah,o,k,r,Z,en]) (by simp[ah]) (λ j a b c=>by simp[ah,o,k,r,a,b,c])] at h
   exact (bo (by simpa[field,em] using C) (I A B) h).mono (by omega)
 have K:=s u p (by simp[p,x]);let t:=ah p g (Z u++p aq) (Z u++p O);let w:=V t aq (dV::t aq);have y:=ao O dV w;rw[show V w O (dV::w O)=ah S g (Y (field u)++S aq) (Y (field (i+u))++S O) from bi (by simp[w,t,p,ah,field,Z];rw[<- el,eo,eX])
   (by simp[w,t,p,ah,field,Z]) (by simp[w,t,p,ah]) (λ j a b c=>by simp[w,t,p,ah,a,b,c])] at y
 exact (I F (I K (I (ao aq dV t) y))).mono (by omega)
lemma ds(b:ff)(S:a6 18)(c i k:fd):(ct b).Eval (ah S c i k) (ah S c (b::i) (b::k)) 3:=by
 let d:=ah S c i k;let g:=V d aq (b::d aq);have h:=I (ao aq b d) (ao O b g);rw[show V g O (b::g O)=ah S c (b::i) (b::k) from
  bi (by simp[g,d,ah]) (by simp[g,d,ah]) (by simp[g,d,ah]) (λ j a b c=>by simp[g,d,ah,a,b,c])] at h
 exact h
@[simp] lemma dN(S:a6 18)(c1_ i k d g h:fd):ah (ah S c1_ i k) d g h=ah S d g h:=
 bi (by simp[ah]) (by simp[ah]) (by simp[ah]) (λ j a b c=>by simp[ah,a,b,c])
@[simp] lemma dO(S:a6 18)(c b o):ah S c b o aq=b:=by simp[ah]
@[simp] lemma dP(S:a6 18)(c b o):ah S c b o O=o:=by simp[ah]
lemma df(S:a6 18)(d u:ℕ)(c h i:fd)(g:S aB=Z d)(j:S J=[]):aN.Eval (ah S (X u++c) h i) (ah S c (Y (X u)++h) (Y (X (d+u))++i)) (8*d+7*u+14):=by simpa using cF (ah S (X u++c) h i) d u c (by simp[ah]) (by simp[ah,g]) (by simp[ah,j])
lemma cm{w W:ℕ}(p:ℕ)(z:p+w<=W)(E:fi (fc w))(S:a6 18)(s:S am=E.flatMap ej)(K:S aB=Z p)(R:S J=[]):b3.Eval S (ah S [] (Y (E.flatMap ej)++S aq) ((Y ((E.map (ar p z)).flatMap ej))++S O)) (E.length*(24*p+21*w+80)+1):=by
 induction E generalizing S with
 | nil=>
  have F:b3.Eval S S 1:=aM (by simpa using s);convert F using 1
  . exact bi (by simp[ah]) (by simp[ah]) (by simp[ah,s]) (λ j a b c=>by simp[ah,a,b,c])
  . simp
 | cons g E ih=>
  let d:=E.flatMap ej;have hCode':S am=g.code++d:=(by simpa[d] using s);have k:∀ c,ah S c (S aq) (S O)=V S am c:=λ c=>
   bi (by simp[ah]) (by simp[ah]) (by simp[ah]) (λ j a b c=>by simp[ah,a,b,c])
  have i:∀ c B C c',ah S c' B C=V (ah S c B C) am c':=λ _ _ _ _=>
   bi (by simp[ah]) (by simp[ah]) (by simp[ah]) (λ j a b c=>by simp[ah,a,b,c])
  have o:∀ {B C},B=Y g.code++S aq/\C=(ar p z g).code.reverse++S O->b3.Eval (ah S d B C) (ah S [] (Y ((g::E).flatMap ej)++S aq) ((Y (((g::E).map (ar p z)).flatMap ej))++S O))
    (E.length*(24*p+21*w+80)+1):=λ {B C} ⟨hwB,hwO⟩=>by
   subst hwB hwO;simpa[d] using ih (ah S d _ _) (by simp[ah,d]) (by simp[ah,K]) (by simp[ah,R])
  have A:=λ b c B C=>ds b S c B C;have L:=λ u r B C=>df S p u r B C K R;cases g with
  | rnand x=>let h:=X x.a.val++(X x.b.val++(X x.dst.val++d));have F:S am=dV::h:=(by simpa[h,QGate.code,Nand.code,field] using hCode');have hb:=I (k h ▸ A dV h (S aq) (S O)) (I (L x.a.val (X x.b.val++(X x.dst.val++d)) _ _) (I (L x.b.val (X x.dst.val++d) _ _) (L x.dst.val d _ _)));have:=x.a.isLt;have:=x.b.isLt;have:=x.dst.isLt;exact (bn F hb (o (by simp[QGate.code,Nand.code,ar,aH,field]))).mono (by simp;nlinarith) | H q=>let h:=dV::(X q.val++d);have F:S am=N::h:=(by simpa[h,QGate.code,field] using hCode');have:=q.isLt;exact (aE F (I (k h ▸ A N h (S aq) (S O)) (bm (by simp[ah,h]) (i h _ _ (X q.val++d) ▸ I (A dV (X q.val++d) _ _) (L q.val d _ _)))) (o (by simp[QGate.code,ar,field]))).mono (by simp;nlinarith) | T q=>let h:=N::dV::(X q.val++d);let y:=dV::(X q.val++d);have F:S am=N::h:=(by simpa[h,QGate.code,field] using hCode');have:=q.isLt;exact (aE F (I (k h ▸ A N h (S aq) (S O)) (bw (by simp[ah,h,y]) (i h _ _ y ▸ I (A N y _ _) (bm (by simp[ah,y]) (i y _ _ (X q.val++d) ▸ I (A dV (X q.val++d) _ _) (L q.val d _ _)))))) (o (by simp[QGate.code,ar,field]))).mono (by simp;nlinarith) | CNOT c t=>let h:=N::N::dV::(X c.val++(X t.val++d));let y:=N::dV::(X c.val++(X t.val++d));let M:=dV::(X c.val++(X t.val++d));let U:=X c.val++(X t.val++d);have F:S am=N::h:=(by simpa[h,QGate.code,field] using hCode');have:=c.isLt;have:=t.isLt;exact (aE F (I (k h ▸ A N h (S aq) (S O)) (bw (by simp[ah,h,y]) (i h _ _ y ▸ I (A N y _ _) (bw (by simp[ah,y,M]) (i y _ _ M ▸ I (A N M _ _) (bm (by simp[ah,M,U]) (i M _ _ U ▸ I (A dV U _ _) (I (L c.val (X t.val++d) _ _) (L t.val d _ _))))))))) (o (by simp[QGate.code,ar,field]))).mono (by simp;nlinarith)
lemma db(S:a6 18)(c d q:ℕ)(k:S ab=Z c)(p:S aB=Z d)(w:S rQ=Z q)(g:S J=[]):cT.Eval S (V (V S ab (Z (c+3))) O ((Y ((X 0++X c++X c++X (c+1))++(X 0++X (d+q)++X (d+q)++X (c+2))++(X 0++X (c+1)++X (c+2)++X (c+3))))++S O)) (56*c+16*(d+q)+140):=by
 have x:=aL (bN S) (aL (aW ab O J _ (v:=c) (by simp[k]) (by simp[g])) (aW ab O J _ (v:=c) (by simp[k]) (by simp[g])));let i:=V S O (Y (X 0++(X c++X c))++S O);have y:=cc i (v:=c) (by simp[i,k]) (by simp[i,g]);let h:=V (V i ab (Z (c+1))) O (Y (X (c+1))++i O);have z:=aL (bN h) (aL (bO aB rQ _ (u:=d) (v:=q) (by simp[h,i,p]) (by simp[h,i,w]) (by simp[h,i,g])) (aL (bO aB rQ _ (u:=d) (v:=q) (by simp[h,i,p]) (by simp[h,i,w]) (by simp[h,i,g])) (cS ab _ (u:=c+1) (by simp[h]) (by simp[h,i,g]))));let o:=V h O ((Y (X 0++(X (d+q)++(X (d+q)++X (c+1+1)))))++h O);have A:=aL (bN o) (aW ab O J _ (v:=c+1) (by simp[o,h]) (by simp[o,h,i,g]));let r:=V o O (Y (X 0++X (c+1))++o O);have B:=cc r (v:=c+1) (by simp[r,o,h]) (by simp[r,o,h,i,g]);let s:=V (V r ab (Z (c+1+1))) O (Y (X (c+1+1))++r O);have C:=cc s (v:=c+1+1) (by simp[s]) (by simp[s,r,o,h,i,g]);have t:=I x (I y (I z (I A (I B C))));rw[show V (V s ab (Z (c+1+1+1))) O (Y (field (c+1+1+1))++s O)=V (V S ab (Z (c+3))) O ((Y ((field 0++field c++field c++field (c+1))++(field 0++field (d+q)++field (d+q)++field (c+2))++(field 0++field (c+1)++field (c+2)++field (c+3))))++S O) by
  funext j;simp only[s,r,o,h,i,bT];split_ifs<;>simp_all] at t
 exact t.mono (by omega)
lemma mb{a b c d e:ℕ}(g:a<=c)(h:b<=d)(i:c*d=e):a*b<=e:=i ▸ Nat.mul_le_mul g h
lemma di{a b k:ℕ}(c:1<=b):(a+b)^k<=b^k*(a+1)^k:=by rw[<- eE];exact f0 (by nlinarith) k
lemma cV{w:ℕ}(c:fi (fc w)):(c.flatMap ej).length<=c.length*(3*w+8):=by
 induction c with | nil=>simp | cons g c ih=>
  have d:(ej g).length<=3*w+8:=by cases g<;>simp[QGate.code,Nand.code,field]<;>omega
  rw[ep,et,es,eF];omega
lemma dF{n a q L m h i c A:ℕ}(d:1<=c)(t:n<=c)(g:m<=c)(x:n+a+L<=c)(y:h<=c)(K:q<=n+a)(j:i<=L*(3*(n+a)+8)):
 let w:=n+a;
 A+1+((30*(n+h)+30)+1+((3*a+1)+1+((3*q+1)+1+((3*L+1)+1+ ((8*n+3)+1+((8*a+3)+1+((m*(8*w+10)+3)+1+ ((m*(8*(n+L)+16*w+90)+20*(n+L)+80)+1+ ((m*(n*(16*(n+m*w+n)+55)+10*n+10+8*w+7)+10*(n+m+m*w)+20)+1+ ((m*(L*(24*(n+m*w)+21*w+80)+3*i+10+8*w+7)+10*(n+m+m*w)+20)+1+ ((8*n+3)+1+((8*(m*w)+3)+1+ (m*(56*(n+m*w+3*m)+16*(n+m*w+w)+140+8*w+7)+10*(n+m+m*w)+20)))))))))))))<=
 A+2000*c^4:=by
 intro w;have o:c<=c^2:=(by rw[sq];exact eT c d);have p:c^2<=c^3:=(by rw[pow_succ];exact eT _ d);have r:c^3<=c^4:=(by rw[pow_succ];exact eT _ d);have s:m*w<=c^2:=mb g (by omega) (sq c).symm;have k:i<=11*c^2:=f5 j (mb (by omega:L<=c) (show 3*w+8<=11*c by omega) (by ring));have z:=mb g (show 8*w+10<=20*c by omega) (by ring:c*(20*c)=20*c^2);have B:=mb g (show 8*(n+L)+16*w+90<=125*c by omega) (by ring:c*(125*c)=125*c^2);have C:=mb g (have:=mb t (show 16*(n+m*w+n)+55<=105*c^2 by omega) (by ring:c*(105*c^2)=105*c^3);show n*(16*(n+m*w+n)+55)+10*n+10+8*w+7<=140*c^3 by omega) (by ring:c*(140*c^3)=140*c^4);have E:=mb g (have:=mb (by omega:L<=c) (show 24*(n+m*w)+21*w+80<=150*c^2 by omega) (by ring:c*(150*c^2)=150*c^3);show L*(24*(n+m*w)+21*w+80)+3*i+10+8*w+7<=210*c^3 by omega) (by ring:c*(210*c^3)=210*c^4);have F:=mb g (show 56*(n+m*w+3*m)+16*(n+m*w+w)+140+8*w+7<=490*c^2 by omega) (by ring:c*(490*c^2)=490*c^3);omega
lemma dA(F:∀ n,Program fc n)(hU:Uniform F ej)(hS:PolySize F)(c k:ℕ):Uniform (b8 F c k) ej:=by
 rcases hU with ⟨s,M,cu,ku,i1⟩;rcases hS with ⟨cs,ks,i2⟩
 let B:=(2*c+1)^(k+1)+cs+cu+2;let K:=4*(k+ks+ku+2);let C:=4*((k+3)*(30*(2*c+2)^(k+2)+30)+10000)*B^4;refine (dk M c k).toPolyTransduces C K λ n=>?_
 let E:=F n;let a:=E.ancillas;let q:=E.output;let L:=E.gates.length;let w:=n+a;let m:=be c k n;let P:=(n+1)^(k+ks+ku+2);have j0:1<=P:=eC _ _ (eQ n);have g4:1<=B:=(by dsimp[B];omega);have h0:(B*P)^4=B^4*(n+1)^K:=(by simp only[P,K,eE,<- Nat.pow_mul,mul_comm 4]);have g5:1<=B*P:=Nat.mul_pos g4 j0;have g6:n<=B*P:=f5 (eP n) (f5 (by simpa[P] using eD (by omega:k+ks+ku+2≠0) (n+1)) (Nat.le_mul_of_pos_left P g4));have i3:m<=B*P:=f5 (show (n+(2*c+1))^(k+1)<=_ from di (by omega)) (Nat.mul_le_mul (by dsimp[B];omega) (eZ (eQ n) (by omega)));have i4:n+a+L<=B*P:=f5 (i2 n) (f5 (eS cs (eZ (eQ n) (by omega))) (eR P (by dsimp[B];omega)));have e0:cu*(n+1)^ku<=B*P:=f5 (eS cu (eZ (eQ n) (by omega))) (eR P (by dsimp[B];omega));have q5:(n+2*c+2)^(k+2)<=(2*c+2)^(k+2)*(B*P):=f5 (show (n+(2*c+2))^(k+2)<=_ from di (by omega)) (eS _ (f5 (eZ (eQ n) (by omega)) (Nat.le_mul_of_pos_left P g4)));generalize hM0_eq:B*P=M0 at h0 g5 g6 i3 i4 e0 q5;have j1:M0<=M0^4:=eD (by decide:4≠0) M0;have e1:C*(n+1)^K=4*((k+3)*(30*(2*c+2)^(k+2)+30)*M0^4)+40000*M0^4:=(by dsimp[C];rw[<- mul_assoc,mul_assoc _ (B^4),<- h0];ring);have e2:(k+3)*(30*(n+2*c+2)^(k+2)+30)<=(k+3)*(30*(2*c+2)^(k+2)+30)*M0^4:=(by rw[mul_assoc];exact eS (k+3) (by rw[eU,Nat.mul_assoc];exact Nat.add_le_add (eS 30 (f5 q5 (eS _ (by omega)))) (eT 30 (by omega))));generalize (k+3)*(30*(2*c+2)^(k+2)+30)*M0^4=A at e1 e2;have h1:=(cU c k n).mono e2;let S1:=V (ak 18 n) rM (Z m);have p:∀ i:fj 19,(h1':i≠rN:=by decide)->(h2':i≠rM:=by decide)->S1 i=[]:=λ i h1' h2'=>(by simp[S1,h2',ak,show i.val≠0 from λ h=>h1' (Fin.ext h)]);rcases d8 M rN cL dq am J S1 (n:=n) (by simp[S1,ak,Z]) (p cL) (p dq) (p am) (p J) (by simpa[Z] using i1 n) with ⟨S2,h2,h2C,h2rest⟩
 have t:∀ i:fj 19,(h1':i≠cL:=by decide)->(h2':i≠dq:=by decide)->(h3':i≠am:=by decide)->S2 i=S1 i:=h2rest;have j2:=bp am rA S2 a (X q.val++X L++E.gates.flatMap ej) (by simp[h2C,Program.code,E,a,q,L]);let S3:=V (V S2 am (X q.val++X L++E.gates.flatMap ej)) rA (Z a++S2 rA);have j3:=bp am rQ S3 q.val (X L++E.gates.flatMap ej) (by simp[S3]);let S4:=V (V S3 am (X L++E.gates.flatMap ej)) rQ (Z q.val++S3 rQ);have j4:=bp am rL S4 L (E.gates.flatMap ej) (by simp[S4]);let S5:=V (V S4 am (E.gates.flatMap ej)) rL (Z L++S4 rL);have j5:=ax rN rW J S5 (v:=n) (by simp[S5,S4,S3,t rN,S1,ak,Z]) (by simp[S5,S4,S3,t J,p J]);let S6:=V S5 rW (Z n++S5 rW);have j6:=ax rA rW J S6 (v:=a) (by simp[S6,S5,S4,S3,t rA,p rA]) (by simp[S6,S5,S4,S3,t J,p J]);let S7:=V S6 rW (Z a++S6 rW);have g0:S7 rW=Z w:=(by simp[S7,S6,S5,S4,S3,t rW,p rW,w,Z,eX]);have h5:=ca rM rW bF J bh S7 (u:=m) (v:=w) (by simp[S7,S6,S5,S4,S3,t rM,S1]) g0 (by simp[S7,S6,S5,S4,S3,t J,p J]) (by simp[S7,S6,S5,S4,S3,t bh,p bh]);let y:=V S7 bF (Z (m*w)++S7 bF);have g7:∀ i:fj 19,(h1:i≠cL:=by decide)->(h2:i≠dq:=by decide)->(U:i≠am:=by decide)->(h4:i≠rA:=by decide)->(h5:i≠rQ:=by decide)->(h6:i≠rL:=by decide)->(h7:i≠rW:=by decide)->(h8:i≠bF:=by decide)->y i=S1 i:=
  λ i h1 h2 U h4 h5 h6 h7 h8=>by simp[y,S7,S6,S5,S4,S3,U,h4,h5,h6,h7,h8,h2rest i h1 h2 U]
 have q6:y rN=Z n:=(by rw[g7 rN];simp[S1,ak,Z]);have j7:y rQ=Z q.val:=(by simp[y,S7,S6,S5,S4,S3,t rQ,p rQ]);have j8:y rL=Z L:=(by simp[y,S7,S6,S5,S4,S3,t rL,p rL]);have b2:y rW=Z w:=(by simp[y,g0]);have c0:y rM=Z m:=(by rw[g7 rM];simp[S1]);have g1:y bF=Z (m*w):=(by simp[y,S7,S6,S5,S4,S3,t bF,p bF]);have i5:y am=E.gates.flatMap ej:=(by simp[y,S7,S6,S5]);have g:∀ i:fj 19,(hi:i ∈ [J,bh,aq,aB,aw,ab,au,O,bD]:=by decide)->y i=[]:=by
  intro i hi;simp only[ez,eA,or_false] at hi;rcases hi with rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl<;>(rw[g7 _];exact p _)
 let c1:=X (m*w+(3*m+1))++X (n+m*w+3*m)++X (m*n+m*L+3*m);have i6:bx.Eval y (V y O (Y c1)) (m*(8*(n+L)+16*w+90)+20*(n+L)+80):=(by simpa[g O,c1] using cE y q6 j8 c0 g1 (g aw) (g J) (g bh));let S9:=V y O (Y c1);let R (_:ℕ) (T:a6 18):Prop:=∀ i:fj 19,i≠aB->i≠aw->i≠O->T i=y i;have hI':∀ {T:a6 18},(∀ i:fj 19,i≠aB->i≠aw->i≠O->T i=y i)->∀ i:fj 19,(h1:i≠aB:=by decide)->(h2:i≠aw:=by decide)->(U:i≠O:=by decide)->T i=y i:=λ hI i h1 h2 U=>hI i h1 h2 U;have x:∀ r T v,R r T->R r (V T aB v)/\R r (V T aw v)/\R r (V T O v):=
  λ _ T _ hI=>⟨λ i h1 h2 U=>by simp[h1,hI i h1 h2 U],λ i h1 h2 U=>by simp[h2,hI i h1 h2 U],λ i h1 h2 U=>by simp[U,hI i h1 h2 U]⟩
 let h9 (r:ℕ):=(List.range n).flatMap λ j=>X 3++X j++X (n+r*w+j);rcases cd (af rN au J++(br++bz ab)) R h9 n m w
  (n*(16*(n+m*w+n)+55)+10*n+10) S9 (λ i _ _ h=>by simp[S9,h])
  (by simp[S9,q6]) (by simp[S9,c0]) (by simp[S9,b2]) (by simp[S9,g aB]) (by simp[S9,g aw]) (by simp[S9,g J])
  x (λ r c4 T hI b1 _ o=>by
   have g8:=ax rN au J T (by rw[hI' hI rN,q6]) o;let z:=V T au (Z n++T au);have j9:=cx z (n+r*w) 0 n (by simp[z,hI' hI au,g au]) (by simp[z,hI' hI ab,g ab]) (by simp[z,b1]) (by simp[z,o]);let T2:=V (V (V z au []) ab (Z (0+n))) O ((Y ((List.range n).flatMap λ d=>X 3++X (0+d)++X (n+r*w+(0+d))))++z O);have k0:(T2 ab).length=n:=(by simp[T2,Z]);have k1:r*w<=m*w:=eR w (by omega);refine ⟨V T2 ab [],(I g8 (I j9 (ba ab T2))).mono (by rw[k0];nlinarith),
    λ i h1 h2 U=>by
     by_cases hC : i=ab;· subst hC;simp[g ab]
     by_cases hP : i=au;· subst hP;simp[T2,g au]
     simp[T2,z,hC,hP,U,hI i h1 h2 U],
    by simp[T2,z,h9],by simp[T2,z,o]⟩) with
  ⟨S10,hFan,hI10,h10or,h10off,h10cnt,h10out⟩
 let q1 (r:ℕ):=if hr:r< m then (E.gates.map (ar (W:=TW n a m (3*m+1)) (n+r*w) (by
  unfold TW;have h:(r+1)*w<=m*w:=eR w hr;rw[eU,eV] at h;dsimp[w] at h ⊢;omega))).flatMap ej else []
 rcases cd (b3++aZ aq am) R q1 n m w (L*(24*(n+m*w)+21*w+80)+3*(E.gates.flatMap ej).length+10) S10 hI10 (by rw[hI' hI10 rN,q6]) (by rw[hI' hI10 rM,c0]) (by rw[hI' hI10 rW,b2]) h10off h10cnt (by rw[hI' hI10 J,g J])
  x (λ r c4 T hI b1 _ o=>by
   have i7:T aq=[]:=(by rw[hI' hI aq,g aq]);have g2:n+r*w+w<=TW n a m (3*m+1):=by unfold TW;have h:(r+1)*w<=m*w:=eR w c4;rw[eU,eV] at h;dsimp[w] at h ⊢;omega
   have g8:=cm (n+r*w) g2 E.gates T (by rw[hI' hI am,i5]) b1 o;let z:=ah T [] (Y (E.gates.flatMap ej)++T aq) ((Y ((E.gates.map (ar (n+r*w) g2)).flatMap ej))++T O);have k2:(z aq).length=(E.gates.flatMap ej).length:=(by simp[z,ah,i7]);have k1:r*w<=m*w:=eR w (by omega);refine ⟨V (V z aq []) am (Y (z aq)++z am),(I g8 (aQ aq am z)).mono (by rw[k2];dsimp[L];nlinarith),
    λ i h1 h2 U=>by
     by_cases hC : i=am;· subst hC;simp[z,ah,i7,i5]
     by_cases hB : i=aq;· subst hB;simp[g aq]
     simp[z,ah,hC,hB,U,hI i h1 h2 U],
    by simp[z,ah,q1,c4],by simp[z,ah,o]⟩) with
  ⟨S11,hCop,hI11,h11or,h11off,h11cnt,h11out⟩
 let c2 (r:ℕ):=(X 0++X (n+m*w+3*r)++X (n+m*w+3*r)++X (n+m*w+3*r+1))++(X 0++X (n+r*w+q.val)++X (n+r*w+q.val)++X (n+m*w+3*r+2))++(X 0++X (n+m*w+3*r+1)++X (n+m*w+3*r+2)++X (n+m*w+3*r+3));have g3:S11 rN=Z n:=(by rw[hI' hI11 rN,q6]);have S:S11 J=[]:=(by rw[hI' hI11 J,g J]);have k3:=ax rN ab J S11 g3 S;let O1:=V S11 ab (Z n++S11 ab);have k4:=ax bF ab J O1 (v:=m*w) (by simp[O1,hI' hI11 bF,g1]) (by simp[O1,S]);let O2:=V O1 ab (Z (m*w)++O1 ab);have i8:O2 ab=Z (n+m*w):=(by simp[O2,O1,hI' hI11 ab,g ab,Z,eX n]);let q2 (r:ℕ) (T:a6 18):Prop:=T ab=Z (n+m*w+3*r)/\T rQ=Z q.val/\T rW=Z w/\T J=[];rcases cd cT q2 c2 n m w (56*(n+m*w+3*m)+16*(n+m*w+w)+140) O2 ⟨by simpa using i8,by simp[O2,O1,hI' hI11 rQ,j7],by simp[O2,O1,hI' hI11 rW,b2],by simp[O2,O1,S]⟩ (by simp[O2,O1,g3]) (by simp[O2,O1,hI' hI11 rM,c0]) (by simp[O2,O1,hI' hI11 rW,b2]) (by simp[O2,O1,h11off]) (by simp[O2,O1,h11cnt]) (by simp[O2,O1,S]) (λ _ T _ ⟨a1,a2,a3,a4⟩=>⟨by simp[q2, *],by simp[q2, *],by simp[q2, *]⟩)
  (λ r c4 T ⟨hTC,hTQ,hTW,o⟩ b1 _ _=>by have hb:=db T (n+m*w+3*r) (n+r*w) q.val hTC b1 hTQ o;have k6:q.val< w:=q.isLt;have:r*w<=m*w:=eR w (by omega);refine ⟨_,hb.mono (by nlinarith),⟨by simp[show n+m*w+3*(r+1)=n+m*w+3*r+3 by omega],by simp[hTQ],by simp[hTW],by simp[o]⟩,by simp[c2],by simp[o]⟩) with
  ⟨S12,hOrLoop,_,h12or,_,_,h12out⟩
 have q7:∀ j (hj:j<=m),(aI n a m (3*m+1) j hj).flatMap ej=(List.range j).flatMap h9:=by
  have k5:∀ r (hr:r< m) j (hj:j<=n),(aV n a m (3*m+1) r hr j hj).flatMap ej=(List.range j).flatMap λ d=>X 3++X d++X (n+r*w+d):=by
   intro r hr j;induction j with | zero=>intro _;rfl | succ j ih=>intro hj;simp[aV,ev,ih (by omega),QGate.code,w]
  intro j;induction j with | zero=>intro _;rfl | succ j ih=>intro hj;simp[aI,ev,ih (by omega),k5 j (by omega) n le_rfl,h9]
 have q8:∀ j (hj:j<=m),(aJ n a m (3*m+1) E.gates j hj).flatMap ej=(List.range j).flatMap q1:=by
  intro j;induction j with | zero=>intro _;rfl | succ j ih=>intro hj;simp[aJ,ev,ih (by omega),q1,show j< m by omega,w]
 have c3:∀ j (hj:j<=m),((aC n a m q j hj).map QGate.rnand).flatMap ej=(List.range j).flatMap c2:=by
  intro j;induction j with | zero=>intro _;rfl | succ j ih=>intro hj;simp[aC,ev,ih (by omega),bk,cI,c2,QGate.code,Nand.code,w]
 have q4:S12 O=(Y ((b8 F c k n).code ej)):=by have g9:O2 O=S11 O:=(by simp[O2,O1]);rw[h12or,g9,h11or,h10or];simp[S9,b8,Program.code,c1,bP,bQ,bJ,bU,q7 m le_rfl,q8 m le_rfl,c3 m le_rfl,E,a,q,L,w,m,eY]
 have q9:S12 bD=[]:=(by rw[h12out];simp[O2,O1,h11out,h10out,S9,g bD]);have i9:=(I h1 (I h2 (I j2 (I j3 (I j4 (I j5 (I j6 (I h5 (I i6 (I hFan (I hCop (I k3 (I k4 hOrLoop))))))))))))).mono (dF g5 g6 i3 i4 e0 (Nat.le_of_lt q.isLt) (cV E.gates));have i0:(S12 O).length<=ad S12:=single_le_sum (f:=λ i=>(S12 i).length) (λ _ _=>Nat.zero_le _) (f3 O);have q3:=i9.size_le;rw[bl] at q3;refine ⟨_,(I i9 (aQ O bD S12)).mono (by rw[e1];linarith [i0,q3,g5,g6,j1]),?_⟩
 rw[show Fin.last 18=bD from rfl];simp[q4,q9]
end
end PEqualBQP.Outside.L_child_03ebf813f14731236e7c6e5469286ab416ac9ef37cea41bd95da1f6aa30b368a
open PEqualBQP.UniformLanguages PEqualBQP.Outside.L_child_03ebf813f14731236e7c6e5469286ab416ac9ef37cea41bd95da1f6aa30b368a in
theorem PEqualBQP.Outside.L_child_03ebf813f14731236e7c6e5469286ab416ac9ef37cea41bd95da1f6aa30b368a: ∀(x1:DecisionLanguage) (x2:(x2:ℕ)->Program QGate x2), (Uniform x2 λ {x3:ℕ}=>QGate.code)-> PolySize x2-> (∃ (x5:ℕ) (x6:ℕ),∀(x7:Word), (x7 ∈ x1->(1:ℝ)<=↑(x5*(List.length x7+(1:ℕ))^x6)*acceptance x2 x7)/\ (x7 ∉ x1->acceptance x2 x7=(0:ℝ)))-> x1 ∈ BQP:=by
 rintro L F hU hS ⟨c,k,hacc⟩
 exact ⟨b8 F c k,dA F hU hS c k,
 dw F hS c k,dv L F c k hacc⟩
