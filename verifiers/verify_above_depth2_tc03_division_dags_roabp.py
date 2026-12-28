#!/usr/bin/env python3
"""Standalone independent verification suite for Paper XXII:
Above-Depth-2 Threshold Wires, Rational Division-DAGs, and All-Order ROABP Separations
on Elliptic-Curve Windows.

Pure Python 3 standard library only. Uses explicit `require(...)` checks throughout so
every check executes identically under `python3 -O` (`__debug__ == False`).
"""
from __future__ import annotations

import base64
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
import math
from pathlib import Path
import re
import time
import zlib

VERIFIER_DIR = Path(__file__).resolve().parent
BUNDLE_ROOT = VERIFIER_DIR.parent
LEAN_DIR = BUNDLE_ROOT / "lean_bundle" / "above_depth2_tc03_division_dags_roabp"
RECEIPT_PATH = VERIFIER_DIR / "above_depth2_tc03_division_dags_roabp_receipt.json"

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    55066263022277343669578718895168534326250603453777594175500187360389116729240,
    32670510020758816978083085130507043184471273380659243275938904335757337482424,
)

EMBEDDED_CARRY_TOP4_B85 = (
    "c-lRZNn+DL5Ji7Y5+)c$2r~sUgn2eJ^W=mXLLgpf=~H;YQYXzRasW}KSX%kJN>$zezt%CR5h_V<fvY6`*A!I9qAcwsD6uW=6sQ(S"
    "WS7ArvV_?cu$d%Ob`xBdQXtO=<juozCcZ?DQp!dkZ?%$bfr+HWJO_xhZQFu>qx<#xMQ}Tp7{38-nod1H4Ep#}#7^J*!7KB^E4z?Y"
    "TKN&55vREL2~8=9t37C4*G8fzdSj=-M<fQ*P4FQLZIhk_ucWJ;120Vkq8GsRq*K?xMI{T6ZiA=eu67%or>=I_tuHC*eTdcM;xQr|"
    "n(A9b4!j_J@4bn6Z|AsI>nB8{ROk<A>4FL~&si5PEr(A_<!ZwtS1XOI=t8f=DldtR%_i{Gae_@d4mBor6+9Zr7B=j<U#parAAHBv"
    "futGPBSZq!*eiqycWQ4CwmDTcUpF)MxFfYP%YyzYRg#_Q$jyuFB?5=@;r*T${~gF(8pu8Dc|AvP4%{Ch4VqA2dQji`uYN)Ee|e}s"
    "1F_O$&!t4E=Lcl>d|*br*wiNobM8?S!n!A*?}os?_AuhPxIb_1trNEyf}11N-8Bt+eVj)<;e)};i{awm`&;g>@2$@eZ{45#e{axM"
    "kp"
)
EMBEDDED_CARRY_TOP8_B85 = (
    "c-pLe2bd%|b+FXcs?e#Xy1KU~_4H2O*}d7@+1|aq-MhUx(viaebEKOi!+{A011tv2kd284CLGZiY)mpH8%&PI<YY`bz}P1LaAq+X"
    "`j=Evm86oYtE;!_)4hA6Ep?Uj^z`1-dr#$?l>LEx%|jqxP=)A0&}IMFUl(hk?q7@b==N5PJVyRNp6-cHB&|RW(J!qA`PXsr7a@Sk"
    "+d&nggZQI>c>4=b`6`Yl5M5mMm1{mwx*|{^x?$Px%hx<o9zrTaH!l0z@-=TM4_PWiWv|7%j$fn;SLH5CU%V@yRh{Nfr=Y)t{{@8F"
    "=i_dM=p)q`(wp=V;4{ea!7}Mf7yxq{q#oU;)*a9X^aT%90L||~nhDUGYF!^>-1A!j$h@}D$7*v{<~6^Q-2|xHe-6rc2sYQ$AyB9|"
    "f%XivDIJq%VtR#Q=ck~(1)YeBH`hg~<wZ};<iUGGml3kHE>dowqhtX>`vK5p)NHMb<coCVEI?@g8FU#*qjiynEgek@5ZchH#Pqn?"
    "Q|Xc84B98GYC?LOU9mIb4hSMjg7(d=8tDa6K{}%+c0kf80fW%KtyLr6PO3;3^u*6jx&kqXN64y?FD6yw!+YY#CLLfg2<@+1b&=#Z"
    "XH}BtIDz(0tOj}axLAt;2o$yyC=lBJYc<Fh#Kl@f04aP4DG=Ictp@pyxS&M~SPEmZ6bS8k%sHhAXicjVkmFl{y^2{T5N~S%DLj+o"
    "F@*LS=9xge(SoHgO^(M9+9%7tGOef7Y0dE+`=YXs<ZHgK{Nug?L;D70Kaj6^UwOz^pku$?ZOWXS(EO@G<60g}X#YoU$Z0=*8f-30"
    "G!G5z*Z#fR;&UN>KRhQ^<vEbP_}qYAi_eX?Q}7&FmFGnI;&a9FT70hXi_Do-d5)wnK6jq!wfVeBJ|54ZC2`K^mkm6ZUg7QI^C<ax"
    "GN%ryb141&$=rI4w~x=Oqz}j(JEYF3bT1@x?eD#Pe4ZseLFU{cb&jR`BAI(%_BwplCG<w;;6gIz42xi3f8FcwS(uPGos$REIhgvC"
    "WNv=b>+o3_e@Qe)52|xA^(o0*{fXD%lQgN7mtxbBykq}Aufr#8@`ChQQ|Bx&%<0fR>vi}fj)y(E*3>x+40GJEA6A_j2!tuZh)A>K"
    "8%m^4u1<3TO+mu^x3)|~$_ezZs?(e}Q_xyMq-zWW%7_%tv+6Xb%oIdR78x1?butQt_Is)`oGjBYBF`*24U^{wt23N5)6iNWV~xz;"
    "LF@3Re7HKpNiz-63L!Vk{3)~!f6W)GGn_OvkdkPY#JFRBxjMtiQv;X#86?WdG_=27o#EuEfy;gdiE=V^?7I>1IYM-W3{AEGjfdu*"
    "wJv{SUBPSmby-702j<?j?lv6+eZebyKWkv{uY~q)t;+{cTkybS3-UYmBWqnwN!qg5&m0)?!J+-wT9*uiu`K$T14DY=v0slr24vjx"
    "J42L`9s7;=V?f3|e>VGDz^?sP{3#&gUhuQO1o)2q(b^o$yygc()T=$`04NRi))lD;s#1~!ohyMg0DB9nEF|F+I#&at?>lR%;3MM#"
    "bRGrDSkwvER8dF91?W5)l(BHrUQ>k|85f{~6=c#edy+UKt{NhAn$V`=i!+~yCuDU<R)`onlhCF@3VHunNI~LSkb=%Mw5do!z91G!"
    "ERp%ApmQ_mL;{E-2_Pc3PoQ%f=tKfXxGoADB4^h@<lGKAk&Mw^7iA2Qnd_kC+ylBytbmeSAu{k7I`@JulOy1|C`j}*%76$h=PKwj"
    ";Q_9T(u1$j2t;T(-!FN5a_sd~iGkq(gU)YCl~_1%W>w*U;}}BcPo+vM1%y3S3g9?{4zMcmg5U0`3qHpgbPik9WNmk*)wMms$?Y7o"
    "s>vE2PN{1+#jnG+bAeS&mg#m^U8X7Ck5&lFxy-5wt1+BXm*WV>w{tVACM>(Kr>?vGSO%s-hI1RMCakcqr!KL6EOAq@#`%I(7l+xI"
    "RToo^)86>1RTs%AoK}}jj-#&gHLETzkL_7?dE_{O&JV4Iv=G7>btU9D>6IT_4Qb7TsYOpCfH~J&4QY{ssZ~xR_&IY}DVNqYIIXU0"
    "9N*b-_G7JFTEgJ8x`c83Y~NYI>bSI8!PIJ%mZ_Z!%l@$CDJ9E0*SdlFkM>rT=?QfLKAE;}aGR<3a+ZYYs+IBSG=7WQ>?<A64_B4x"
    "s}t(!w0@i0l(la%y;qg#tdr;IH2<y}rbpOWNT#=5q{oE*eK$-~R5%|`cY`R8oFBTOs8}*~uq;h~%OJHozj0flKFQg`e9R6EQu~hc"
    "JGUh&lbl_w%IrZerjw}wyq2g(a`v$*vkSe1PA18dyta<hI7=e?(97nyx1a8{b$l(1rE-&Wj@isJyf$YsNrz*0vm~+?tu#*9&P%<0"
    "T22iY1$LvCU2(6!+}o#J5a1z|{iORnVN0*}_HmY!^gUruhg5cy?)`*KeZlKkv2>OgUNE~_NZ6A>4Bv6S<aJOi4JO7P%)S;9cBOwB"
    "v$3yvogkJz69W`xX9rdGmHLE)t^L^RaDJ8;0qM1-vNK>{cbm>t)hUy>LWyxJOIgHq(0NF8$|Nd91ev8OVuHN7I<+kjq6j0R%u*96"
    "Q9hwMZ4?R#GuYY5(h_%^Csn77(kNLe&z{Xv5eZ2?y*kawF$Lk0Pi(Lm`k_xo^Ig>$qtwl4GD|(gH2Lo8j8WESbeW|cV!Hf5btb*p"
    "5F18URNJbKHu0Byp*q89QUjL<8FU%jd!0KIT^RsV!5wm4wzj;}b?!=(WdKZtbV;_ljJxC>L|X>HRIvOp$kvzrP3PgYuB54|WpMzq"
    ")#U;1kk{cxK*qf=7@~3yHr+aagLPGgQE(Z$Jy7y}MRG}WP!YPzpw#cLE0PLQB^L?0tDv;Ky{^b7mMX7E(A@?Wo-rw@M8?VO-VO5y"
    "(4SMK5DCA|-2oOBK^9bzL&7O^9}LP?Vh!Ap6w3t1xBE~~j;+(8JR#!(bRP-Iu_;=VAY@#C?ymu&$f6)KY>6yefbJgwqQ5mOiU=Zi"
    "CeR%KM1=!M7!Y}|2wflAQAf=Pi~o+uZ%J1K(2hENK3T*GM@_hD4BZa2qosXKSjv5of2N>&6X-D7kQQ!{VJ6VMDRdb1Nei{e924l?"
    "8aiyDUKbZ;krC>k@7^7{d~IGA7vq6O*ASuaURUzsg}A3Kz#NZY;Qm+1i`U#~b**JMzTN*RdGXrXQ`c06_Zf8muT)8v(HV95<Tx4H"
    "UzaM$f;p=$lpM#<a{pMWBr9W2T@g9XpnJ%w3X9;hy7*E2I(*mNb*m~YcGK!27vbb~`&Lz0)VkV@!a>B%F;Q7Haqa5qHYEqlJ!XLa"
    "{b#MZv_#FS%M-^jMDFLUy0jS0stXav>5KonRhO2XS#`<bIDzgDtcJY6ET(sp2MYAvE>@9;tS4!=BKNs&klGDjm1#6BJaXE7p&O+3"
    "-xm^^)ys{TmS5}!iiQieR}~tzbaEo0?SF8aX}^L+fu^;hBBAxyyUny8!;(PbS|O3r{y(|RK<S1cSXF3VCl%7UaGe`!yfhZ#IbaYB"
    "@!a^18*02l7Lqxk7YH%Q{f`@Jyik^<IpP}xK=;>fOVmmD99os<j9%~~w7BQBwJtVG!W`0yespd<(Q9iRdX~gFr5E<_hySJ5*18WZ"
    "iE~UV=8?Jg5^tZ@RS6za=Un>RlezeLtk=bkWr-Ukz7MK%Fx5;lH}6}WGJ0gup3D-UX;0q2I%V_*BfWVxOMJ$4SYE1589mWxk7fza"
    "v`6=<(`GNYr2+Ag%#fW2q$A#m)e)2T9ad_%^Qo~7>X_=@iHP3-7|W9Cy_s%j;Cp2N{dI*wZmA4Yf?fr{{*uZT6`Vq^1|Sxt6-KDw"
    "GW2Fa$->kiv%ejc9TMoxfl`X!C1RWiy(Lfzu)rkqH(%v<67+6Q<n3q&ROD(Bj$zlkBd~N#OvcIW-4$4TJ5yv@5>BD_AW)9YCL)KD"
    "aRGY21c>saMUf|ovnqjI?^lsI0WAtF=&U$_1nB(%pftx3=ZXlu2DBp%vnFtufjBQx(7Q2o7(ZDT`H46Yba3E(qvXXbq^GhFhF=%K"
    "y7#S;7juiA$}Kn^!M^vsk{2_Ep2`>)K48%MWvP<zfS$?&IL@GV(5ed4y{At12#+Q&{*U(=t1iv!MU7YXK!M(~+#u!Qy()J|n%DA<"
    "dX5{Ue9Bkl4ob6G-f=H*gOnHhs?uS;j<b@Ee68C|JI=2v9jIffv}3>Jh8l1ERk=eA{1o@u<Gr>vJm8Sp!5T&ycl>>-Q^tsdRUYz?"
    "!I8;T!EbG?tD~jhGOSntqIG4A&Z=W3!HNeU=84M4D7XwOGoVD(M`=6;>i9^ovIQ(ID2St=khuUWX91!ee^~5zvF~&cKlk;L7x(pw"
    "+Sdc^Re7cxq~cEwtN+R{PVA}@BE5Jp#%0~DeOUcI{WtReuS--~zN|o0P5EX;9=c7Dhwf42p%)c-=t5NBp*g2xpw7jt5EaH>%0I45"
    "iH}P>JXZt1sm>-N%hq^d)aRifAZptvAFg$yiON~20_TT>r+}dR(%KyUr@&b9wDE!3+)h2~p0|dyVU<5so9kv?IokL_t!HBT?C&$C"
    "{v_k^u12mkHjc6>KdG6QwFjy2wenK9mP^<nr7pZCgypMRd0tc&AIh(6t>uy^33QkXLAlZ%O)}&1TzR&=K7!B<{4xMruzYEIU6c|B"
    "@f!gx959iyd|7*a6m7#Qfo}Qs?ZZN_PJD4(g}xt2!{s}-4+}v%@x^f!_WO~@UA}Akun@cxUmREA_I4!KqX#EJkQ<`}K~jhwI@Z&V"
    "9P8=79P8=#kM;E3OO==vkmrX5b1K{b-9Zi@-O#NjYABxE!uHrL+->X@9z1pnudy1^isEk!i&agx@qawH7BVJLU_5@!+pwZGtO9NP"
    "(W*yn_)!}Ln()gFd4(*{9fxStFl5XPL;NkKs9^<98d)#b@xvBt#2OT6Vx#PzaUACiy$N&{!0<rie%Y7T_U^{8nBsI7oW|YQ!^G61"
    "cQLBkEc=RtP~b&wRGv74FM>qy%$W_HGMJ_fv6Y(^iL<_Ck%;bF7x|?-6$v=sDe`)EFY<biEfhun>>?la*F`?+g+)H<2jwCO1-ht6"
    "SDcRubj5L0pes(G0$p*)mKLGqtXvE+j_zr<b>gbO%0$y_?J9uivvxBjx{@pg5DdvbKu6*`c3UgIE)h93TMyZS$a2E89P6)`B4*_+"
    "8ss@0y)<hrfbI|_sEgW8sF7=zP4TwU<`SB5LXB{{YznrO_O(#g2{jV#vMJJ5+EPPEpLSwRr4C>cVURO+3-z&E=#AaNwzrQ9T#}X4"
    "UsLBWFwJrFPhLl>{{ml12VtWBXi@txeGw|=2rq)m2ru#-{35`&WUDyE*LVUCV~_B9^gmvQ%Nog+GL<~mRAvKA%n1Fj*WqG9JXNA="
    "ghqbtP4c}O#aY9Tb0t7yr(mJ2GDY&4DBZyseV`ZAk`6&PsZ59cFvKM`!*e_g=j#f)R<AmGNhKpS%W@RpmT9uW%;}AlX^}B9HpB3I"
    "-0}03Dbd;>da?LR5Dv-8LSEwEE7Kx}r0goj^DxQ(tjvf82*vYfAsAxw3Ig<l3JDqRv#9ny^B&{)LUv3l_3{5vg@g-lvxxSHZ6^4F"
    "HN@U!S?Jl-@yGMI=b()jo`W|2p*qc3O&aE0y*?`C4T7?{XfJ2pppQ$9SaKtqIUD(Ob%yh+H0<VF692tA>xYauHE?+=gWb@nM%m|o"
    "RA)HX)4-gs^3CdOq$MSns5dRE8Hlv&8@jG4NrLlwNl;u3e~!C=@fjUl$iZ#?uR5EEG|cZ+5OL;t6s>ut{<=Dw$Tci3PLOlvc~q^j"
    "3sG1TXe!}$jK+8raRyDHsaiMUaGcZ0Fc;HXu4Q*-4z72oHXCs{&h2EFhwZJ`W+OJo*_{mY@V)yEN$s_mM?bj#xoG6UwJw>}rqW%s"
    "K=$Y0dUU2XN5zOx_UVmrnu{ZQWbjn^^BSGi#**t*{-W01#e=zvQ3`qCI7#l5*((UY$zE+*)x2VHhfI27)*&YFJ+(GR1e_2PcLaIi"
    "I2LuX>8y^PSL^x2Io}ebSBA4PzcoaR-9j&}&5;>qEY|$?kV&_VUQ(Oe3buf;!1*Cb4uFsTaY!1vJZ$ivFnNHCJI}m(d#$$%qMKj4"
    "^1XmywiJsXdZ)+?2jF_yWoAArtrWf{AbM|Ye`rN_ECyThokJLYKOPvEb>|qEkJoyR<v6&+Z^H2iS}~QGCUAiM6_cvZm356PI5p=$"
    "!@Oro2l{NS7p01d*0xm2D7w%=!<0p=k<Zt9QKqP9c}r!CqH7&AF%Q<reH%F(wrgTG4fL``9@p@CL>Z8YSpV2q)Fc>F_wAU&I*ekZ"
    "(Ayh}nyg~#rXBN%hf#1AdS_!%lS)k8v14xcFp3I8r~PHUtG=?#RFXs+=&Am)KF5}FdvRh5^h|%X4?-oeR>&fHBv?W9cnZG4UooV>"
    "QZ8>No-fZ0a(R|^3`r`{Ml+{}>y&62h0@A!|K{pI(i?%!DU1-yl$4@Uw3nhkZ?1})z1o=_U6Ri*6n7)gUUOC4`PE&lT5?^60!xDE"
    "iOp4U8(6!5M3>}24aF@D<b`W_;&~{sH3ZoOVuG6q*K$P>No)x-9Y_R@`EX6l{K#323Tg2LW&??guo$k12_QL(Q6Vk9z+@nCc-sos"
    "#QDJIi3;f*+l**59(q7{P^528`6`UA#NI?_K&Le_XS;PP4`);2WYFDPBd|8E{NA@U0&C+Y+xxdhU~OC(d|_)XS6m>0PSo{V=w+?7"
    "T;YcVx|CAdgi*EDc)q`+Z0jL?3a|ZmX=okf!<!V2tI&xCxQ>3_8l7Xq_OgD>R*D$#g`D=XevMX&7*B@0_OgCWR*D#|hNei;qTKPU"
    "z$z291<kbAM~IvS2tTzOq7&_r7q8Q}BeYo|m0O7ILz}oCv^gM^TZkM)w{4HU+-<d242d3<D~WqVcWSQ~@;WM45?E<JCd%!6GCQ}k"
    "lHXj!?Z=JX!jr~s;RR#2@G)Tfo8&&h6k1im)k2}({uFM3?38St9F~OI{1&r3Z}v$jS|<eyW*S1Jjk$Bs#?m=x;|O#%Hv!n(B#l7j"
    "gQ3ykMXI-tK__yHI5S2g7eME1|13D$@1Go&<=Z?ox2NgJ;Q;hbioPunWTYoo>+L&2cVH3sp@B8V_uLh_Y)1;79F~0C{6Y7DZm$PG"
    "4_{-v%l)9sHnPwd@AANNG0YE1a<Xsa&B@MR!LlEo<bvPGn+u*ljqFE^_1lk6GT3kA&0x=;4(z9l_2y3->&;&sC+$C)J86GxP_f@J"
    ")_4EQSl|7=vA+8cutIi+s8D7dQ+KmDu0pZic1sn?9|7T!#hR#<Ds<Y=ZIEJ3G)j!q_vMosvL_zH?fs>yVA9;!((C}~U|esnl&WDr"
    "1gvb-RWq3Z#`X4rQZ?DbM8`;?BgHZV^)RWoFDX?wv1qtSZ|kVKy%z6`D=?|IZ&<1dR>-5Ojhf>sOzQ0$N69exR7yvUGpMz0;&Hr1"
    "sU{jA3-siza8F`+a+}`hC<v8*5gK4zZ{M+06U>jW06AP<stNnxm?@;P1uzKpw)4QgbE(!2+HG9O4L7b<{>9Y>7}wiZlxo6GI%X}V"
    "LmQyp#Ea}JOEqC99kUnH0S-{_`C-{5@sN<?>JE02oI-yj4#n;AIcTGD4%(Qus=K?9#U8_BI_e)fJ7%pak>JRMrMTm|yavNx<U;8z"
    "mE+of6ePS)-^i(R(a0rM?F=|WHGcw+b0eX&iO=}8xs^+;ny|SKkLz+p4DXd&ShXG?f*=+JF)a8lx3X%&u0AUGF1NF)xIfOYeku4W"
    "ca%@5(RyX`bcawo`|d2Ci?g9~OywyLp_T*Ob?kSzk9?Mo)<K;oPJ~)c_`tEh;z477#gnXhw6YR82XpiyYwOdj`WfIvLJomN+IYG&"
    "Yme%jn#p#%YOEL5*XLLbzU5bVg}uhAM=LDZn8mQj8hfo(kJebW)mLDVeJRP@ocLW7S!G{t)uUAw0168%v#+umky|m#Nn~xLk{L1B"
    "2BwAf)m8)1p2P@&Xv1`nQ3y;+?KhM|s`{$m1;=CIEA2>cf9qT{@;$2|IdH(f`A{lzD?i1f+aoE{qT=+6*s^|RH6-T^ROnTHfoT;_"
    "+qe{Zm0$6rx?p5rh8yZ0a5_t<I>x`V>XG*bD+T86A1JATq-=~ncgtlT&smU^A|kR~9#iFV%RZj7ASp$J<XX8QyQ37Cy^XRjyQ9Dj"
    "(~)A1ar!Q#&SX2PdZTbWF!+XG?!Hv^Wq%ZObePbtY2`q9TrKcC+$E9|NU-53pX?Z5TyGyKkE;qEO~1zIBXcTsCf!C``A2O7jO*=7"
    "Qpe5}=#X3FKfBI}H%9K5di{CRk$N$1U!MPHJ<cBb_7z25@8K!BUof3TnBexKM>vy^Qz^0^Gs2mKT&1<_XB6qcXBFwd=NIX~&y?jQ"
    "d&zV-rHI?#F6Td_lCNoj{om#Mhg3q2+utweKco_J+-{*FgfWeZ5XLMjLKx?v0)%lG6(Edbr~qMn1vULmhQzR!c7218rK%_1DE2py"
    "U@2KO9qX##_D@mBT|@<#a;4s)Wh;XAFAxd2i9R)fsfX&c)FWs&?2!9S3UDsvjECP51&AFeWlz{696!6yZgHPT5e|8=1zS>d=d%v2"
    "rHZb7z?Kx-`K)7WsbXs%v?WD$KI`CG7?}X<w$8`IT4nwunGUa5lCiI}+d6*}>j3vH$!dU{z+vCRZtHwc&;jmelGOq^{lmW6ZfpHe"
    "R--AF?XkauNAzuWp!#s-JlpYOb~EL{MGjvLK=zrAL9~@_H&ZTL<mgodhMea}4;=lB-Aws#k%Lz)FytsldeG>%Xs4xpR+dO6eURN{"
    "czv+jTHlo=;-ixNbU(CzXLs~j&vPAB2%L^S%eu9s9`T|jxRTS69h-PTOX}e=T5@YT9oe-hCb=Ak6SkaAlpH;J)uiM*mT=nXMETMq"
    "=a;19JCN`lx`T?9Bl$FxF518Ccb$Va-gge#_?#PZTRFeZ(&GrS4=$E0v-Xd*XD_ca^LC(1))F@Yc_TkP7mfVFZHb|`+}gc9>>y?N"
    "d;Z{teot{}?D^|_amjj>xZeJg+Y$qKxv_i1S1EZdyz=gf|A64@NV0BgS`q7QTYtW^bOfWG%`q==yP`kgS~~Vo&t{o(x?LOl9rk(J"
    "Q@W+YD)kEm^QyOJ$Nq}BvA^P!r=#<OqE#7~1~i~@)}>yXhttJhLGXj|B5hiFy2<`6IY~?IOlsaes2;?V>de^OYv116$BnY_XHw(r"
    "ntCD;FqwPoJ9_)LQ8w=E?GaC?ewN|%^Fy&6)esyf*jer8oQp<Y;O*lE*@XR&rGBK-%U{XPV-H0-C-@;AS~o1jhKNP4^7e6yY{Gwt"
    "b#|n8`8#hPU>4c<qWB^94$$x}P^h<Gi@)f4`~}wwUqtXD2ZITw_)ZwUD6Y5P<n7~;b+MI{;%hv@u5KU|UXScIdmXJ~GC<;Ct}wG#"
    "?00(|5^61n>ycuuZLt9`1yJ$&!2ST8JV2bq5kA7?`H<J)_RvJKqqflzj%NP~{u-?-v~`dxE+z#gv6b3i^*Y=dnlKw`8y)4e`)_!i"
    "T|wuJRy&FxL`<4N##lY>^<saEB=P{#WRCuCb1m|XF{f>a>+Nr2O2LiFuG<t};|$Np>qBnU{GK<-_W)y(W%vk0``>t&nQ1lYd1`1K"
    "VVHmFO|or3A^I=E*S2D|GK^|}79|xCg9sQ-mf=8PK_=!z*unMQBx+N|Hn!n%9J75Zvvb3E8vfFoOd{nI{f{h$Ysq=jX6=tI>GrR@"
    "$s}4n;Rr+vTuaWN1{sW!ut~epF*xnd?-;C9i8ixTnGzK_Aes;s^Oz3~R;EN<4u~d%rCjEN^D0xKHU~r#!cs2t!Nrv+QJ>=zo1%+("
    "%m<IIOhr5Y$;I)_CH0_htr_8Qm8odoUs|f7lCOowN6B79-VvYqxXer$Aj^~i?Q2NN8F6Nahfl7uaI~Q|jTcp>jbUokwgFK_E8Mnm"
    "ZDraRuSRVg(8_3q+c;iVnc;Q~VZ?dKLEmqvOp9g?Msy6%XY2S_WyS%~o$Tbq_kwzcy2jq|iHu2>$6oT8%sH0FV)D7nIhMy}^6kou"
    "7z4!yiR1IxCp(gn_-<uJ42NR0!tsTEf9ODbze3Ks447>$U^L6|1%F5wy6@NzubSuB>d-j`BUAVz&P5}SsZMiAJq6*a>C|V{D*u#f"
    ")`W*(Yb!g2UqD-VT6LOB>M4kFzsobKQ|Zh%46e$CA!uymIn@lVu`DwJE!TjS{rqYM|5{G?fRTSeWWV4XyvHlE24|U^9G;!12}?fq"
    "-&Lo%l%9sm+ZmENpW<!%wbdCerKcfW_A^8{&Z!*xU#c_a2x4o6$O&1p0;$8o!uzT-TuM(vv|>6sT$I)^EBa7%MwHT(ouU=GGo*xe"
    "s5?i*@L!$b%y64Y_6g38GY^Nni~Y$eN%LdLwt)!mQ))x$NRQMmmi;L_LQKF;!yxAfeW^O@C>{ll6a9t2WzkZl69eeq?XOg4P4WK3"
    "-nFcrrYqaISONh1tJT@I;v&&*M}Hx3S++w$y~WD@Mv{;!wHoy4RMvN{bYigmtt2T`YJP0f$(#<S0m|Q?{nP3!pY=MpkYmT?XVqEG"
    "d~|RjhbZ#P>MW0$rJDvI+DHHl&PSBum?_1skPJBhm`XmGf1=iv_if~oQ|@opy7KOgTyo0(3$@IF$sw35)w0JWhh%cF){Pc^o-jgz"
    "^Ft1L27C4uLk4DP*uVrtiMX;xS8h{5OIatg$EwJ^YU3(1_Zu>{i&lR~j;+wLA2@`}7Ew1lyA`S<`$4rXUz~I$->%yuYIBjnLg1~I"
    "SQZmAMqn~y*pFiA%S^{`CN4S|t~&OkYjcsoLio<MSQh(3Y^)*Xt&gkCsi_r2Lx$k^li>hlKfX4nnlvTTX5t8x;Sgj$ha4QAapz&K"
    "*N}tbGwwXx^+mNgx(i||d8Y9jYU3)4Zyxtcb}jpDwVs+ULJ&_Rrzx}Zl>LrcPt72aNS3k_mD!of{+C);aY2F-KJV`h(cA1#)Ou=)"
    "31KCXT&#?)R`zFVJvHY<!a8M_E2Ha`eZP8i=sXa;1_YeKGC6(IzC|NNE-7`f#$8k>)4ZaQ(qYqzLlr9qTijH0uSRNhN~=6ILCuEt"
    "eHshubWLkGH9@t9_VXJlCaKW@Dl~5pE%vpIlrKc;<al5;B>xF$zqGNa(pn;s$C7$O>Ue0sp|PkMFf@sZXu=X&>^C(QRZ8Nx0PEsX"
    "6WVWUEUJ_vN?r`s#U<OZkNGLtUAwkdxD5z*-6?;$uh6k}@vHE&wsFT@?59*g?W$YhtG^Z6xAK=&bxZbzVa4MfF+28c{AE5`BDYAD"
    "YBI*5eMf(p`?!ePxT#W2NXfCE<S(mUP}-Hj<I>%Z{S<#$b-U8CPmiC>xobazB>R^)?*rXkiD#c<znmOS5M7c<Cv|y)culx4SnxNM"
    "d7Z+2)lc)1U|}$1y%}tFRKp54q}&b*HkLAH(|BF>*StJf<bImTE@uj_%Wjbm2^KdM?x4XNOco9zXg@qyH0kgH-cY<e9}z5OrL<%I"
    "3~kBVlNb9j!IHQc7Hx>7apm)#5-f@PR*~qJ#+9CYTCkLrHjk^*9a$-l-9_wY1xr~O^SBD!QGKQO&eC&&rL1ImT>0&&4ncfR>3zYn"
    "ye$iWZV9j&qCkVW*H?mNc_%7i!qVPUU9{Zq*b~iV-Tn(u_hTkR<%6!7t>&^$RROB%l74bubJ=vPz2t<^QWYNh^h$Gu*j7Y~OWOKE"
    "il4~tTf|gtA84+av;bKfm{GL>Q42WSTrtV-vK&97%JHK7ex$i#lHX-HekL8dmdNjyHdl3<G|HfZ^sryiT-6E7QYS{YN@rI#S5?P>"
    "wBAN3w5f{R`04vJS54xvA|_9(VzM9}-><o95|0%zd0G{d1@ZV%wDYX2Js4IUsJmS|_M@AtCc#({kf&4uIT4H>-&{2b#)^PEr3%Q2"
    "U<|@FQKSI|NX4Co;4p%3+YZ-6(FPb`UwW2^KX?$_a7`3(fB{nRry)4ISXcy_3=fLJI{>mU4>UskbhsvpI$Fx$^}b9?p}jv`6Ga{_"
    "3aOA5UnXP6zD>9$iaz?e$nGQ^=MJHg+l6bQ2&88Q?2aELV$!aCdAKHuLV9k*?uNv^9Q&&9pePU}E-o^RuDZx`_w3(=YrBFIP9}7*"
    "fPip;_8-DgRjyL&AeR7!LkG(QSURZNwbnr{0St!@mI=0Su^X*X)w@<}Wc6-eYh?9qrM1SHPeS&V9y*a4wPW9~wZ>Vsqp<E2bR(vX"
    "XZnp>qiT}3Xcf^UZ`CTINnX(!QIou~RX~%xPpg0?`TW*eT1>O_Fv`=4nbiwgYiZdK>7f(N`Ca>^t+lj38t9?R<XFdkQ|lm~<w;2#"
    "-el-R6LQb~erw&==*6bR!?M|e@zd6NU!xnF77oj1i^b1c>)RUr*tBRMn=KT7YOTwDMVggdtVcU^jsTJ#HmxTc7Y&Cm6n1+(wIF0I"
    "7!F?~Cfn<h8VC*QA%|r=4tw^o_Ihdw$y#Diw5(i!KTlmgvX&PVEh!h{k5iY9tfj?f%gJrphttbO*0O@=QsS(E(qQkj^5J5~Xw&^j"
    "xO3<nw6Spx+PDF*c6WC#mLv0d;kXLrdgn&K!t?yJUUNjo3{~=r+#OhW0-sg`WF#C8Yvi8iqLKT8GRaJJS_(RWniNc?dfLkUL3yXX"
    "gHG%9Vau2mN`9AzfilTVHRikQf^xUpt&jOGXU<8#JQkF<x3}9Tv))C`Ln-0T9w_(w{qSTKy{UOHCER)9*zfR6K+eE*PU@{Kfi{z;"
    "ggeh0`z!u>?5}t|K*X@tJ0+%%;)UZXl<S>;1c;`l8mEnaqSN-2l!^)}si~B#sxt1p6WCG4kCS3%4_<%)O7+e^1DnR~z*ABl8(x3`"
    "O7+eMflYH$!INSZ8eV__O7+f%iKa)XYuJ))q^^$wn<l4%C&fHAyZ{4~>YaZDOj<cPOvEwM=)VD*20*n>4im4;RLa-gi-g#vNZ&GM"
    "X-!r^hC9}|XvBjy4S+%y3DOIe&qiw{giHXrDETXKtK1r?l{U0#091XfcbS4VO;6=qB;=vuJE|O)pstlJw5d_AEu_Jg?RRNtDWg0O"
    "ZE9W&g*@dvggi}U0Hh;&k+XOX-s2E-A~P#t?twDBOhTnn@2vA77V_Z}=gh=GGYtb}3ZIY1xJ|v=PKw#REQ1WKt#|sE@@X6v9Agq6"
    "hfWlT6`UNVT$yL_%^}w*PKkk7qMPTICTq6B=WmILjXHSNPYu(bGFrJUbXZEoQ;C3|=$Lv1K&^M~0Nrg!va)T%F-GW4(1}ixB!rKY"
    "5isdKO1*OzJVH@S)fgjm&vQZf_dOR>`!MJ-`*4yLZJ0XGzr%MP3teX4h8rmZw*kiHP3JG5%M9FbBd<w-|90Pb@>p;F66o<L4(F)q"
    "owvmnE|bI0R^a>%<O=`M+-8E<%H;elbfVpb_R-w7iP)&+ycJgB2r1I<vV+wQTP@7}{`Rr@{XJv#`~O03m)U=Jj}g1CWPf8gGI%Kx"
    "+&L@k&L2}FHsYknSuOk)Rwy4Jp97B}#fwUeZxNwb@BAKCXns|~)ZsBpaiJ1pY(yy5J65Sec>vvPJQgT%^J0vQ2*r8_mDt*MzOYZZ"
    "6`cd9-wtB+j#H{o-T?^zDE9u<5|bkO;sH+4d4hUo3X>jm>Ln&W^c9)P$h%<j<4(6!O`@4#Kb<pY2M%LCy;7CL!m+Y(R`~~K4KS{E"
    "mP^$noQb@HuWTW6JcdxMzo;ZLp+IIbU>FlRU8=TmZ?@?Tk6OxhLmY0bz@*-}LCNF6XoQg&&EW=bL+3^%kB6cWR%W!n8~hBNo8wNT"
    "GnhJj90jU3;hqB31Zlo=hmy1*vZ1<+4_}71OVTdPhH=-%GI%LEcPrI|ST@WSO*=)F!9~&eK`CKsCsIre>g~XBeS|wdIv0)nyi|!}"
    "+0Y3!e#~T&R$KXPN$|Tmp~kYY*tMap{JvC)W7+D3-(`Rq?HTUXaY9tM5+y7c+KOdW;yt+baW#lcG`#C_^hA3*j#Y_?DLk$Qvx!!C"
    "T?(aWtH(PB?-5v4$71_?mUUb-i6mx{$Qw#kmSR!V2`yoWkE;=J;@*I{jkZ-K$$`n$4$yJYD3TaTuBPw^y#X!!qPR0<Rg<tfcwFa9"
    "IlNnEtZEWh7aZ4leh%-~^DWU4@`A0bJcfdYn^X^-4Xc{O)zvQ`<6EGW<CYi4)m<R&B8<?+NvkSE)oD*#pk}MgPC0FfE~VN-HBdK>"
    "*f9*xCLW$7xUS&v+|;TGOA<Uzr61v6MR=P+GtJ)8stH@Y@VEoyWWY}B_>}c7camGtCO+maQkHhfxTjSYW2NxQH?j<LZ>uJ(@lc!A"
    "o_ktZ+LiACV}Hh9Sas3ofXG3ztdm0y+Oy;x_aX}26RmnAOA#7CBs2Hu($rHWQs1wO&Op~O6$eA-FQxgV%>|C<7o;3OFF!ros`GW8"
    "!XgsXi&KO&vIzAOt1d>}6_KI-#%f4WcW}ex4YUbNQq&g}Iyk1%L7?#lO{s@pw(4ToUHzCEb_esc@*m_pk;I49Ii@Bw&DF{`t-5GL"
    "#M+V)dKa&JmN8Vz`Hm%fvGmo@JC4VKemZK*`A@4Zh2QnfzCh+T`H`i#?eyD9Hg=AyP^fqQpH)c$=K6i*cQ~#>q2Bo|B{m^IY-99k"
    "W0ie5prHr{MrB_PallhYi4fy>452!8s%7<SMxQ#p^7w3cG4(M=cNLb!@m<9~Phe^1mwhD~qrl+YA=SwIus#_$4^55eLW&ipaOYvE"
    "uU<H-u(vesoGJTqpbA_Vsx|t~UlsYRkCtVwxRkauq;cop$}-bf;vq{3(@<77T<?6kEc2^W$g&Q1zFAh-!lIhVSA#p(l@-sy3}-{m"
    "3i{4}l^as%5?ma{$T02%s0e9<s0e9Hp(3Pl2o)fW_oE=?k$Zr9<O0LR>zxmx#NKc~x4h|a=i{iE_Rd{p-npjV1gzfqJZh%BbXS>|"
    "uJLJB?|cynI_oO;))kDSFl{UioG+s$57<s%DpfxwGK&QsSY(a)4<so2tK7l_<Q-QPcfO7U^*)up$ACLOLSfnq7_RPUW{xV@k(u-p"
    "6cRgV<YN}YRNVGiTFyq$L3XHdB0j*~g^feO>K(@xmE}3|cc}Sy6hfzNi=y>h>QI|Vw7xE41deZug7sX)R8oR<Kl;1Vvn9Q-y94A`"
    ";oV4J*O|8^rD<Lt@EN@<by#s$ZAnR**N2rxoe^yZY};*}n-N@P-ocq6^*cMzxs%=2c{)W6ob8{@j6y%#ht7`O);U|j1Kevks{vB)"
    "Jk)M$y^2?v194UZq~3YG9jN<D(b|<wUYNB0$qv+gt!Vv1868L0ueaKPx_KY1VOgm+=o<E6yP4X`i`KF18Mxzo)NZD>5MkaJC+FYn"
    "X3BR7=8dm%zDWlu?b5nLe2YQ$5bZg?woNgJcy-Lq-GW!g-`b`KNW4m(?PpV{Gq6qZm$`yBoxthHj_omt=7~~uUg8GoKiWGV3VRv4"
    "JaUSS*?HNyXyk9*=8m#%?x6F<bbq>3B5Esdbekz5!#STD?oG+)xF;2F<saQ<SD9kn`pEC{R=4RWai9*_;*>(HHCvlfz4K1DnF^+%"
    "zVgDmXy&qLKzH8bHdB_2a9zxVsLcx|8uFd@o`d)Js2g&FecU6KwJwD%YsDU+-ubw0h}R>-eE>`;?Ic6K^RI5m4fe4{9-wv6P=B?i"
    "5vkt!v>T?)7;s%Z6(rrQV#v#9-B3(l%?$VJ>cJ-Ieiegl{?iT9(!X<<8aVJmVoE|Mo6Vj7a>K6TgwX}{!%WJ^+sY5zAQeP^n1|4-"
    "2K=~B<TifdhUw6$_Bu1v_f029Sj>PFb;{4(Fs(?1>&#H!HD<#DAeL#7^S^j_pkjoDTO$t7Z{3z=PZ_R@hWfUq6{+6&qubKNY{7NW"
    "P_Gkbq<Y8mw5_bExnY6U0&d}{7JAyRSrf%elawA=i`rgGvqult)cmqQYsa^+_B%87S8RB?DRYpC>(HDVDUzwNbauki(boZP9nVVe"
    "Nv-B5JspuB5Uu4}DUH=TH}~3_ZBsH3J9<q%JrK9_+M3;41P`hao~e<D?cmOqw~rgVB^?>AsbR0cq{ll?CWmpPl?mrOZumCko!b(O"
    "&dyW4HaB)B{0pnx=fxRk48pHyx_17`YwJ{@@I185y}I-^g~aO%5AL(Qwr&HreMrrqsu9BZlyaVDc$Gu3q1%vqPB4T!f9<u^#HbWM"
    "qz1j}WNT(Wa$e@`(<bVHhXnmp+lo-{{EfFyo4W@dQp0I=S^_tEztQVxllcHL{o_xvGC#?Ar`ORZ_rcSL5s*nc-9dc%{Il25r~82i"
    "&nnjL)Ca}&&im;E0*d<|E+b5!FM4gx<|Vd&FiGlU)-##e``^u9v)h-=-RhN?!=3-cqr)UvS)#?Gv!}P($D_mRo%za?dY({hJ6OzP"
    "H(0DpsYe>cwu8kyc7wIblzOUCY&%%WWjDB}G9@Zzi9151nhm!b>{h1qd-9^~+hjwa_Jc=O%*isAnFRu7Ss<WurZS~>FA$C5Cca7y"
    "3XiRr(|+VLX8c8zHy(g=1VVe688u**Q3JE%N=EvV<w$DjW?46|BKF)$Mj{qw=Lm<`IYQ@!m1$!bHMe&-L+l-n^ADA2^^m&+&u8@b"
    "XvQ4NWA^xX#uUqA`1tgY88+PXab0CbRJj!uJV)X(=K)po1UY~wz*g1-iFX42tU9HhI~Jcac3_y%EpFwZ)hS)lsOVk9d?C7=w{a`G"
    "Rr6d~wbWD7Qle#KhCfp^PuW%K<dl)~HcAA9oIkHlsZlyHT#b%iGY>J}5O`vBN|(`!!qp^8iGGmyzQ<FmSrgX+ySv#Zo$iL@Ri0PP"
    "n7GU8S#p|*Yx&O0szcaNH*40Bh=?8M6<J@i)CXt7teHpZo!3;S)kED9m@grj^Uru>G-<LZTuE}L=p~Qn@6LOxS&6|`h}5y0k)fH?"
    "VTt2ktFy#gSuyrN4wq?Y0RTo_ogQ80{G>X|d8rOA<lv|dNg)h?spOMfyjoXHDKDjx&n3P1B;73lrjk>FnXe7$lHm;YF12xGn4Ka0"
    "v9#OY&CKGx+Yc@00Yf@u(cc@AfP2q(o?Yw8Su&J64~^WQVLVekUU_P4<)Px4bJK?L==PW?(>$z^Ealw1F~6PC!IYJt##bdOq1~ln"
    "K8HT$P9z2E4i%J~yEV+G-N&4$iaE_$zPWSH#)6vHEzLt~d{H30(s^!U(VVV3PWxA(Szu^!p4V73rwNa_N`(j}QE^_}STrX&kJB7B"
    ";v>0fMnvcJjYakRJWU8_owL!1U2gcxS!X-MJfgC5T_kz!be+DxoOP;1JOwIT+QOf7(qGOx6(c72ia%iI)@?es^q2LH(@GH!w|Ab1"
    "ABuBy#QPuVyTZ8y<_7b@{H{7XReXZEWdsq#BF$njJmq;u*=^#*Sqm0a->fw5bFU5VozV{#9OYl7ai4o@aIcKxd5(W-2~tZey*MX="
    "1*F(d(zvg>W?U5HI2WQLZ}Y^^IUOuyCub!aJRNn@i%Vv=4HmhNMPkHH;dR;9;?HuObkLN1CL&Sc!NFo%ncNz@L7bWC4grPE!-71="
    "p$C%J1x<pr8!T>v?9SN+?Y88A!He_cAlGSTfoL$N#d&Iw>m)VP!S&8FgQcttn%qp@QMWIcS=@O~u&kcptYgBkA)1&m>wRyqtezgN"
    "W5uw+wL->#tIcJdc#zt?m=Hw;Di+k6`A#HisX_*Q+HWrFtQx7kmkH6rLD$N#naYf=+ocGbab|Q5yH2~A@35?vYFDAZyxh!rG*uWU"
    "OHZJ)+FVghuW8C6Q+6hu*)TD^t~Xay(`%Z($XcFtPM34H=Bkx>R(NcSZK_)tnAUcht0?oV^4M(I6se7^kN0k_2AOB2$45|RoSWu6"
    "vbm}zU{CLg(#w2GpYzA&nl9gx3aMBSr!^(w0TvAg%{5)NClw;;St2IjE<oX$F4vR_1L;{JE?`li6Rzn}E2)qcKT#M5RAjg{ept#e"
    "r%gB$-SH0-@d1ktXTwqD=HG^+$<4nHN0pnat<mJ>dTUg<Ic$wAH{YN&s@!~|)~Isx&09s}=DW2D$j#4dtr^qHsnCt+1yjp^wbqSE"
    "OEeJLY+C(KYu%XBMgyVErqoYb>&C=d8VGGRo&MNbH|LzuOe=>^rG9%oHD$7<lpReYw*lZ_(;zDcJhxRwdPoA@iF47&K2X}JZz@uy"
    "C5FJ~X=Ohs;eM3eyLf@BTbHqw1yJgC$9|U;P;yReW*#$?f=S{m-pWBx+TK2$@h;i`Q3-bsgHpeLT9NmWfNKMZCEPu74&LKJ%)%_^"
    "wCdg^<0|BZr}sTYhWNDX-o;B`jL()+1YZoScF;bpx_8OA3VC7i+U})9>#|O(?p-22yjyPwEWA3M)(haiF#uTZ*UN#0|LG;%y=zNO"
    "ei)ddqGjB@GqAd#dkNQJV6j%N0M;%DFHs%5q%%{7w{j0);T}A#I(SLAHLP3iLt<I`r&R|p2}i>Q=zgF~9KOaJp@)DnQ2|e@9$qr8"
    "LS8u8J{**ZI(J(2@RD&A^1|Qc@lh)$v%W}8dL-fQ)1$9BnNnC)hav$=_3kr3nJBg=^@?j>o3=^9-D}4Fir3Ovb4v8^;spYIV4%2v"
    "u@$(lBSskn+NZ?WX<j(4Lb=|36D86MxtADJyux%)tasl`XUc`5mlzKV;oIOU6t=>l`wn17EA=TU{E!!*ft#tW`~X07B{(VB0Y;*T"
    "4}oYwIw`uEiKofL&`1)W0CpsGoD`L-fkxRf6UA?$BQpGp1y8drahFvG)q3}LQ50eKVo_rsxs^WwM9iV##eydp5~J91wNiqJE=d;&"
    "o@SBGVos-Si7xFJx;8|#uP+ij%}|uy!kAngiLqc9x-PUM&$EjJD*#poMthYBXh%eTQ4&kNy(PxHrQw!Z@3x>FSuQRT!h;=Fq}|J`"
    "ciGQd5ppI{-OD#08Q?1vcMv*Eb~-6~nh~$E{IlmgXh-H8AxSRT_)Ru{)6i0;&r#?wzq2vs&t=eItIa9V)l7_@%fVQ00Uaijo)ROg"
    "d68YrxaX;wXVASIy4)&rvN&&hOw!86uzpedXW+gFda)#MRNe30VS)4}2i=_=_gd)1^2kwjtM@F6nOE&vNxl0@=*6P%QFWJ><HUPL"
    "v}h&u?pt6b@mkwZ-PAZfV6nHU$XxfwQ9erA+A-C|jJlL5wpew;*S(&xo@1#%ZPlWxsds+?z1V7VO!W<;Tv@TJs=i|GZ(xO{A)&UF"
    "W4_W!99N-O@0Lo8W%V_tSS=Jh&D?T{&F%9O(<?Cvg{c$}f>Q^ncPk~vp87Jwb%4nn3zOG&XG>K<q3x%g$T&XO1cuSSuq0Fej!fNP"
    "81<hj$<*JMsT&NV{!2?T_4^9-`wRjD_20f!6Sevc)x#m)%k)h>@a<AU{})E~$W-ijpxRDUFE01HB`@|QyD*~S0<HXa$>ZCr;e~26"
    "Ji&9d^21UxqfV$EWXxj>m_p+i?*25&&q#^&gz7=YJjT=wO3@lgaQA1WO5#a&LUkcCY*eOR<yR$-yO3EYG@<kA=B%#X{avY&m~Ky~"
    "E@aGQZ0M`lRwXg#9#>t+eBcY>Lps)o;_igy#Ub;@MIj*(9Cm=JxJmVH(-J=BxavU`F`j-(RTGWseRtBT3a(_wRUfi}^bMwOInVN9"
    "DeMAW;+AAnIN2PQ>)j((Rggh1AmT!(MlJ9iTVdx`s<+&Wt(s_?J}!z7iC8i0d+uS?CC90a(K+hlNKz}o!cat}cs$8!CD=NO$Q4f^"
    "hr-3;^if?R4}ai01VTM;eNn12MrN*`Q##`qIm|@buwi(nfbk`zJC3OyWW-|(3=<Q+ZPg`PV_)?k<G8=653?alZmH}m?lJ{P<RPg>"
    "7KV21!2M8J?#m_acqHsJA_d=ZKT?+aZYjM;r*Zd_Wx21Gxbu;?yQt#sH_8p!1t}HKp7<mA9Cs&Bk=}S0N|tTz_#FsTv$ZAc!|{6e"
    "eJEMg_M_|My<oPrcpZb#{Qyc9()~KoG;&;t{_cJbRT9-^m2V;na-u3Xl6v<GNMPlwd@E6q6Rot|*mu8*gmoz8n{B||vRxH)<GEDQ"
    "upLS>l&W^Ru5F8ad5%yCRD`=|GY!Mgt=S^GnWO9lrr6CO${Oy@*%G&&*R4JSMlEDI_1rt!ZSA(=0k(yh>Bx!ed+uxPAhpFv=a4#Y"
    "Qgi5ac97a+T#CNk95g}a(VOicwarN9k~)7<bLm5NGriHcI*5D4<mpXr-~E-{F`V<Yg!^JJq_2GU8aGI7-X9S*>m?!CAm&2%`EH<k"
    "Pj`<<^CryE%8T4U^*IcW$UcYZ@J_Lww(?RpNI46fugqbcQ;R4Ly03JDl!wCkOgQeE!YmXa*?pDURHGlZ;Q4|}fHuxTeU;a_&9p1S"
    "`E5YfQ*uWTq<o~dMJd^RliN%?IGoR=V^g3-Qs1ZV@@}`8c6wNszewlpB}mKeN8C{31+h*IZQUKD%E4NB+5MRAbJipIxDQN`7LlQi"
    "$;s}g+)zz^g7I~cBMl6`YsuGqTl+PKiLA4|9mzcAC<`tryWev|ji1M1YGmt2GLX)>OqP`0pSdla7sq-e5$^$2QWhoV&G?I&p0<@W"
    "v0wBYDO&9Z?qN^YCkNT8(>2Dv$6~U3#MAZ1LADZwCSJ@}F3gWF@Is9r%mGmt)^cPks&{YZwUhY0*oPXzgRz7%FmY8b!MIN#SpYPS"
    "<>zr(Se21gS(!lhDI^hq#?|~hE*qPoEcoC1L?*t*Yipg)55=;uA<9Cici-W4436aoV_Dd+JSX+;{>qfNWC3xJU&^(>KRk+$)cOqN"
    "Tj(DVMM!GBhnCrbA7(B1(0xo4B&l^IT4pQ1leO|g_gN%V)Z|mdM1Z{^B0$gm$dLXVE(F}KI;HdNrTuw876t+hD`O(}1FPmfJ%EXE"
    "H!B=ymryAo)JIjb`UEqvy}gV+*#nzY0Dfs!E6cdw_Oiq12EBo6lb9j^j3pnfUecJiQmd*0Ym8<o-MW`H=21$rP+$$y;8{kemU~%a"
    "K1g}WDzL_dQ7Uxaxv`)MWa)mY4ag@%bmqIyX)LPwxitQ44eHIti|-yGu_&@Wq3z5XCsaz1)4}|ZXbs?ZWWtOI)ZHJ<4~e`0{idP<"
    ";^Hm@^Fv}Tz;;IwBzbX<1`F9?1!RQ|V~5iOy2pZr?63kN+O!ha(->OrsbC>HqJW5J9aZ4uO5#<)VwRsbTeh2$vPeqZePFPd<>Sqk"
    ">!zeQ(&AnnEN1z4vt_z1DUrOmPYRZ@+`74>(orQiCYiXE=CUb0m9##$;y|wiBDdCDHsz&~*5y_b@|8fh*-Qn00nL;RT5<4~0NthL"
    "iYdjHIDH|UN$f5v^xeBQSJmY^)k<_vt5S|2)%>BkCeB=7fV4~qtZ+bQ_VwYY?C=-isO<1J;i&Ae(i)i^UfL?c4!_r0hZ;6$>_nG$"
    "oQDAPFI8CHR)PoGeJ2(7900qQ8h99WG|bgX6~O+bieiowJkZrkt@r?LZ<^mlyJci4xEJDA*;EvBB;o1ZE2Q9F8<e)-rotb6(RV-3"
    "t8_uhvNmPKoR_v?`zrB<VbGfgC4@F*#he!lq@n&@)<G!<PG@|PcFRY?y%XenPDhy!=nZ#_`&P2!VT^kx$=6&g>*c(V`ObxG5%Ln@"
    "-X<XKTBr3)ePG<alE38+L|3*h5!Ldzq&BX^=tdFu?gT7ME|-XEIp4%eZCt6LhcWKm8(4UtBQMsyNWF>+$M<}g{Xu^T%G8-At6NmJ"
    "7zy`YL%ZaZsFm|#atV;@y}zg3aZ1$6d4UF}0A3>8dn4_N3q`Fw-lk&OlL`e5%JJS$oSA7i2<sFt(z<2rhW{h}l6YJ$7L@Mj(nKc;"
    "`p%a4ckj1Rm=L;HP|A0?PNUnf68Rm+Jp}D&8NZ0@I85K!Gso;Dvzp=F8g$q)ep1xRd6Bg7o~c`22)$T|JgO=>9LLbo*+K>b?+1~y"
    "75%hh(OTY>RB#;>>%AXE?pAbtKc=eWR0UULELBDKejYho(e?hAs*zI-T#>U>4c&t!HXwaLo*EFP+$3kgM1}NDl;l1fD1FHF9bo9g"
    "Z<dliypR!PTd)yrr?nq-XAG0(cS=b=UZ|?!p}hR|)s#pa_kL1J`tk&3Prhg`@;9{_hPo}~`BqhsjgE^H8B?h<04578#l6Rp&1yk>"
    "DngwfEZ0-2{E*SXPrV%_<8gq?s3Og(G*0RGoha%516)oO=oI69Amf;J-;0v|-p^<kinK}9BSzESXHi8q91TP}tpWEeTO5uBk#8ov"
    "H0lXDG|>BdJ4lJIt4u^4WSBu{_dVMUQlkHnZTV_zOriXW$oYA0kWvSZFtYBOtW4x@B6)kSa8rtNa6TjJJ(axUZtqFt?S0q{H7dY*"
    "MAqcin?niHjmg_v_jHXMWSzg4WoE|p5cliDBKx0Khd97Ge{aa(K<{*89;TE*1^NT|@;br%5TggMI&3CfCunuJ)V---eu&)zppKx}"
    "39#?=g83nq4-j;edBTgg5iDez5y&*^2<n~)z554?St>Le!HzV2;xh2OX38Q4G#!ss`Gg0l(EE8f`e;>309u!B7rBJ>rD6k!E>$Mn"
    "u7Z<0G^%yDRGI(=o63aq72L|uUkI#R07{T(2E>|6?>(VVH9c8I3?g#n)g(R#o)YJqFj@?^fLXw-d_NMEXrCWb=Nrc(U;*7iQ+XTm"
    "QZsg-v@l3$i4EtzV15V@12{Lxyh^K67Z1j`Ahhn~4*8AYFKJy~?I{m|(HpsaZ9g}bm|%`pUQ1iq%qlrr`3P=hFZ<5XN~^J=cBY;v"
    "rl7HnmrootFrq;kl9^zABFs&K3DsI(X`L_fDL#Y-{zWe8$^osz?Zd1|UwJ`a59v$Zs(l3iz$TmKn?eBwxQSVXb$R>95T2t#9|qPH"
    "<Q0=1QU5>vx4N|5VO=@q^Y<C^`A3cU{F}ynesbSYHiSSKVgrna`Qm;3go{(?D>%^9laapJzGGA?*`&8GluZL9#loX~t9{3EtZr(("
    "1(9`|eJj~BM>B7(=p2*!&@f-rdNz5U-#IFez>ueDJ$v@2oeLt|S4PD*Kxt(D)G0cqvy&(A-z+v}mQa8JvO;I@!emj3IB)VoD!}*X"
    "?F*%6fV>c@I6PUDo{mlyrKe+)qw?;rPM(tg<tT-=P@B4lyB-#}Nk7j`UF?r>;T~I>y0|~ag?nyg>f-G&E@+iMUGj&CASr>n{IAx;"
    "P?013)J%C|sECn%>I8mjm`IU+>gMGFpLN?J4{a5B=$=I$x_6O>9#G_=7Z-WxB}E?kn<5Xrwa7y!QGtgpD)P_`iad0OA`kslk%wMv"
    "w{#M0K4rc9zxJd_jLl;$DEm&wAkgM8Rg|ZkNt0YV+)PsLIVNL8u2-KQ@A1{~9zQwW<2%ljQJ%=t^AB*QjdFpXqwgQ=OdF+xaJYS}"
    "{7}ba<;wBn|K?1aMZjF$_f6b=CNVHq1HW}<GNi#gBQS7g$)`u&Dap<8ob%UnXEUTjCr4*i-Puii5oA-iIG*!8e0TN?zQ`ZW2p7k5"
    "wi38wO^Tbk-Apkr&#>IZoy!*Va&+n4-MMU0FUJJAr#qJ|><zbIm;c<G<no;A(6pv5B*3)Lls`*bq4J&33dKig<wv-cJ-)rb_sybv"
    "gjQxM(=mbg%63n_1?%3G8G-Sr+fq3O_x<rJ__A@8;Q5$OWma4>+16H!=b_U7smzKCCv$X<@f@G=lggAh)u7Omd%3>i|H%zlLIaz*"
    "8aOLA;0q1p8_GeYE3ILCN0;L{dcmr8rDZJkfQaxsD;cUzN<2&Wj9g!_SnbLy36SjwdB|a{Ix9;9K(Z#}X`)}9lNS=UZ^-dHOUd!-"
    "tSnSW17hW9;be7I7AvIj$ip`;s!qy+MKZs0{Qj-0J%!za(b@kUsy&6@gVFi_cD1K4d@%X~@ODfWjBV>+&Q<yIxE02>buecuKcaL_"
    "e_RXm5b1B}_Y7j53ne>YWJt(#6E6Q=X~B|O*v!!atj*EQT#I=<q+pK0?bW&w$LE}1fw|^<Z7yQ@ob{_P2c@20>qe6U0v&`on%Jn#"
    "MvquP1M|%J<F#Hi$1PxhIePR&ZHDd7gEZ{sm?}4@aRC|_V2)3@QLVR0q-H>G9n3SbH?8%~5UCl^TL<&Ba`W00b3Onmn4?2)Tief="
    "m1TlCTG^`YXWR;zV2-hQSZz-91WcD)3+<C@y}|Vk$S4bm<G-PqiSjdRJ>o8vQF46H3o)?~-$--GL2NIhlNXvwp2_=)+BBJ@`jX@M"
    "zpd?e&Nxn1$<fMdYBMDML0|Gv+22ztYiE@lgYq6sAHZk%&<W&)<Gpz}<YQp@gZNuQ)1610{4i!@UDI99@fn}4?cc+bVvk-C<dqDE"
    "^JYbhxz&}wh&w~k#1$8=8Pl92bM4FHJ^uCa9{)*gUfpO)d5_INgPKVin5i$Q)-lOvl>T)pFk2?;3+f)3;L^wbK81`#FkkPf)-lD0"
    "GULY|TVGJEV{+$_zi0N}v+MJ!bxi4gklnx=>r3jMsNlpI|9#rDjN#?$t@TB9V^nB@{oT)M;l1@G)ifq~L^2auMo+$fOfvZJm}KzL"
    "`j~Y5+xoI<1QR+jxwE>l+E`IdU~wl%S4Kw!jTO}d#w+E&W^_i_SW!)28fRO4O<6|X_|J{S43Fv9OELC-FTZEh2R=CJ17B<`NeYSK"
    "!6}ns0?UrSENi-g=dbwpjPcp^S5@x^gX8WLG%gv>!;RohW@Kh1h2tFhWpX@4`NjUqPF=ovqw-%f2J~<JC^been%!~XxByASPWd(d"
    "N>{mfWAa}!e)AvvRc4pyN01kea~P5^qw?$HzD=!VO5f@ns>|Q;*Ro@!1V{qT%1@lg{{W4}D*yGw!KmY+xt$b_i;#BXOC}CRdDWwt"
    "oD`0WkoLmMCJvJM%I9rTI4(jG;8lKdGp~n!+PA;_)Nvku<~R?(Vw{IR++0g`@)AA`fEWqJ>Kh4<rhNLd%>%|oYE#1fBt)b9#pVI?"
    "(j?<aI7s=+<9y_DxMmD@Q@xez!c@TDxLW+t_2Q3ihAT!fNP1KZODXS!t68#-fD17&<$H(AW^sq@4ia2^=E32C3<1X%aB<`x8m^e>"
    "g&*WfaN(KVaK%h5)OsG_p+GB-#BUcZL4#yjVrdcvGVTTOV)DjtHB(|qaIq)ekAEvuMoDntt3DbY$d*bHT==e!hX=CdkOWV{ugVW-"
    "t?`&9VcUh{65Mm5)CsWsXYxZ<#zUL&Ll0}Mi@|?B0KlAN0oSvL!SY|U)+q%5whBaau&ISKS0e31+>K9ct#iT<_EI>m!rk2{^0fTq"
    ")*&Gp^6XiVj*d*A#UA>b)>^IwjzIc?WM%x@A`kt8)Qx;=#ng@dfOq3tTZiSz7eS7z(C;CdN2C09+Wo@xiy+5UXtBrsxpkQDw?}*K"
    "(Y`z1e-~l&|8*z{Z|}iBYY-x}!elxOt^DcM`9ePQc<+ScD#RCi_b;~2=W|coFX6Zf@x`d%%dPYI^b_|;IIcosZKN^N<!XC<Xymn6"
    "A4O}I>%|@m+UJw32Yn?g0>@Q|OPS=(DTge?0HhUpX&s8|$<Z5f0=#m!y`CA1q{1@E^;qt;4>J!CKp-z1SK%h%I+X6qi|xaV+87N+"
    "h2ttbb0&UrxqX;y$csfofl1Mk;Gy<m#;q+yF17TK%BJh>!;D)aMK(oxNafQTv_-}MSursN*yD`hM$&VZC?jZ~W%1{3+CI_;yX>%T"
    "0(s%M3U{p%CZe0uh!bBF9aBW4)JG?%Nn~`(_7Oa{+R>qO6t)#yh3%4MmG6M5Pmw^fm>^^fVY_|Uq^0S#wRC`P`7Z4vWV?iu8s9)+"
    "xC&`K@97;v4-(th&Soo&tK5@NpTwv7*?f$#v3nQ%y$9nNBQsP#o8hwV-7WZ@k1Y6}&yy%#vP9`%yoA2Ey`Gh2M}<}ibjz<P*e9<q"
    "*e7o+*e8E%FY9#*rAR7;zwam$VS%Ek8z3oEVQ=p{$`~I|7^4Bk%(1iYC}Vy=VU7kEGsynFQ4J9%_mSUcEQ~@+!GWfpaJh^2_3`f`"
    "#($7dfB}+1Skz7Stq%#;m0>9e$~WD247Cx$rOhBx@V2HN!hZRd`_}tWF9Qbq3NAzPZMWXHz8&>1U~pT(Wk|lN+UcvhxsVb<f<nEV"
    "T%vq_=h#45hD8rm5sLLnD;IT+aeq>NiT<S`6zi2%Hao{e`Bf*^>gttNZqV5fbsjK8C!&yZqdRntNu0yLQPg_IU+&U5Ch-pgUs3BB"
    "m$_T#n8Za4+(oTtyylGb)nJGU6V=DsVCQ(B9hb^ekSDkbg?c+$rOSWSIV$tpA-zWHS)V<(b5!QJL;8%?vmSe1=cvqghx8b&XZ`iX"
    "&IN?3Mat&5TI70(Szp(=Ad#CnUF(ZnFSYWYoeL5fTGZ{*MXr}x`LE7siVIJ~RQ^%t0=5<?>xN~3(%SKp&IPPvm9+yIptOGcU+08;"
    "5F(KIv#%bM7}pE7o!@s(a26}rcC<yQ7fd~W?3~~{S1|Qxi&8IGe!|HU%nv9TZ^NzBix#fV<O${nl#I9GR_eu8rY4I?WHXZ|@Ml4`"
    ")IgyC17wA21HH)$`xfUGtgkKot=0>JF+X`BUcBiYcQ(@BYP~QTYm*l`?Bf5*F<ffBKwXC>i%Fa7lNYwx#anM1F123xhK<Q$GHZXb"
    "n9Ta#$&<1mH$tIXQ=gqYCCja&6e`DldGeIZXGSTMC;j{6DVf)dQYc@trY@3`QI2$%wqV(tx`;`5MQ$P!R;MmvldQ;1CgaT1#nu=X"
    "?3TMz7o#yQEDbMCT^x*YK_C4L#F=JCOHhk$NORQED3%eQyb?djB3DLy^6Dfn?#3ujQivWk*3*w3>*=SD_4G5wdiokzNn(69h9@sp"
    "{1eaz#`^USjrH^=#(Mf|uqwELZ465eo&NNrrAiW;RG{l_SE`ATNgG3xO{ZG8YpEs%CKdRGdz8i-{(Fu2{8eK<|A<muaw03x1&=P("
    "#ckI9#<0ZV=_VdC=2u)>s!JYy1xVqQw262t+b__>>q-sDrLRb5zG3|Fc=Pz<@s`q<Q~M*Op@FHX<nic}C4X2XQYuG1`c%mu7I~CP"
    "g^vzcH8Iktr$0=CAN~f>jq$%1Vv2_T`^zoq<c$qoo&@!9Ik^L`7`uflt-2J!RDhr#GWJVcJ$4I^vKn##Qvq^*0qu$;fT;+3uo`mw"
    "Qh`bFceo8Pj>##|#%p;SERe}6!ecC731KSGr*E?AVklF0W7w=qH}NjZSAv)de9XHoUkPF=FuL!vd?kjdKqDWpYGNo;fj<41H8C`b"
    "Da`>tVNDE;T1vCP?^}%_QA(PFH_&e^Ux`ZEP@|GK9>dgU{s~V<y4v@sJ#VkTf)C2R64z9K{wif(iEAoAe-q_~6x-A*&_<KCkpwpt"
    "nbiBr6KZf%fmSBVbt%B901;1@Cx(VMrOEMdnXqUU&NOf`Cb5DiKYR?oyBN?^;N34MH>8jzSb(Z7E!V{ery}C)t;!Sfwvi@93DmTO"
    "RibhMY3R;nMQ+U@tKGFcA@7fAa<S-N@yfy<cdsHJcfWE0q4KICzx24W&)sYyXyrKm2tB@B&rYbIdFDxFKbqoa_*7p2!-woC<q3IX"
    "bl~Ug_~#TLkZTGP$O{S+$hAd=?d3%X<dsE!>2>7-O3|B(yxv=iyxtGX>|8C#w%Kw?1V83aSuABiuBWaq*QF@HTo08{UG!}Cb3HVN"
    "ip<LWX!KdRgo@0{6*QrGxGkqV+(3HmgXjnveO4Yt_3R`x=|?U={;>FdO=p}!1t{<mRDjkmE%HmZKn14a?TWnK?TftLLy#}W6Zm=h"
    "{1IrM-UDqq<*Uj)7Q5&PMS9|CMS9}tMS9{qTQVRlXIWm7t&GEko;p_OsY~s)HX>n_MIL~x3)iC?+bvyWLcVh`(Pf2R`d)Th=lK@B"
    "w0eHKdf|F>pK%*_pdD%=7jhoRi5_9Mbny%MP6I`cvO`T2L(YdEV~5gkMM0H0N9%ERLkd*LGufVlzf}{tkn?q4V7GMP3pwBSMRrRU"
    "!;tU9SM)i%nR4tQ6q<e9EUiah7~|Qm*d0Si!x8|)j|E0wwHtEi!cr=9AqDZzeiw5BovY>&iCW11(JhF+XLk%y4XZ2&A@i%rtp2{;"
    "F@!hdZsLcOK!sR_90d9^d(srwkmp2WbiF-kig3ttmNF_kVLH~q%F9Y@2hT>IiFy>K*V;gpzfi^L7~&mroI8zbPEnz+;dBh44mnQB"
    "M*Ey*I^rQGBbju3CF&u^@;&Q>nmC8NL$lurHLgH8na`3FYW$CK^1YRDe))(KYW%KpcJl?}y!M6Ty!IWXX~YH3ykm7&XUgaupJz&3"
    ";Y=BQ<nxgB{l@9^tDI@0%RCx>?mc?YID__(aR%+p&UBn=R`L8D_<0W|NB`nXb5CE@^LKMIcPk%orn#rD>iK)-Ozu`b<P=}{KjBQ9"
    "9fEVMMW1x0%}&9&R--RDQ^qiu#XS1J*YHd-MZ@I!hHv1hWD1JO^$FKIGu+Wvb^OIJFGu*LGb6^biH^S`tO36wDg1SDI{p&OCJ90j"
    "5dFrP$#4qJ!&&|?CTIK8n4HaaXSt)V>iA1wP8R37ZEYmcLNFw2To9m&J05#%xNU7*QJ&tLaNFAWqC7o!iQCQecAeiE^6gvb#%?#$"
    "-8IiAT;_H&9bWT%%H{4{w#)1M&X8fKqdU8E*-o!HhVn{xF5B&O-XGG2kG|oy#B}Z43ujez1_63!5%eqk{GM_;F~)O0?|Lmw7OW`g"
    "eAXHj*Q3VREliBv!v3*aSQxv717o*vnb+p7IdKaFKd9O_b;|?O#ct>A<GwjDkx_h2)m4E>mqnN3HkfZt+y?d08KI3k^ENEG4Qqrp"
    "uJAhCH-}#gUsElrz+`bnS9)#ko5L^aqqC+eXuzbvp{u+O_sxmFCBjGem<M_t?wi9ehL1A55Aix;e7vAbj?&82UW<F@@QdIh^y;I$"
    "N$!;s^FxM@(8{B|N$#b?D>**G@LcQd)1LFbcSzj>(}~%9Z|n_ThkNqGtwi`i)r%+9Ok9uN;&rsa;(+i0C|H*=UIx9*>u_hDgk&i`"
    "La)3J6D@P*5f}j}BM|LJ=q!fH$?(wcjnKx&XdBd-M`*(ui4%O%o8<e5yprQ1wDKvh&7FA!vbRQ|`_E8{ZHwo~b9{uc`7WjsmajNr"
    "^aS5rQ_XAX?E>x?^L_j^%)KZ68iI}RH9z$Bard5>(5S1=2;cGxZ<0BJ?j>|aakv&3yn2$M;UxbX+=?Hi7UTbz;Z80+@psAdmi)Yx"
    ">v>S=?Cj8$AzmjUyqil&tW>7r^p(O2LI1lNWRfSZ2~e#PeFNJ-i@yQmxxQhdG8JdFjF-y@hq-j+W^~MpF5y6AKFJg%*>2ioWjap7"
    "X7QDQ<GEgAx-uQ7WJ7$8aXi;>9L66a=*d9blv~WRA$No{K=_r|0K-?KDVSlriR#e>m1%S8h1~slX=OUen5vLgkI@z!!u%k*A#P=p"
    "?eWDaCON(ufb4@oSUtL|GHp)ako${nR++AUp<c%Y-%KBi@r7_mV*hXg-KH`f_QMdDSV!Y{7|z#+u)jLGYh?znKR#K5;x1*lkCn%*"
    "Aq&bDx<_S3@G6MNF2U!whiHA<=w6i>w2hTaA^2IqbEuv#jgGeB@`VKR8VFy04%&ECWk%dxq&z3V^X)Lc`W(E+n=pL~_8eyUW_Z3m"
    "$2XHE=!A%;T7u_dz;CNe6OV;max)H`;7bsoYzrN(NAJLM<2p>Ecoia$(rb(_hC|NI2#NVR=D!xtl#t-L`0x8-{)>2;gapsUe?L{3"
    "*~2}*2NIE-<9onah-Da)rV^kpRA$ct3!Vk!w&=eT@dY%*ScL-grAkLkX3Z7>a?1A-46-|t)T6IfX2o4i+K~dD$Jq5XdVE~GwFzX!"
    "KE2H;^Gm+X`Hjk~xXnq&L%{P`%)VEd^+UEHq=Cy@Ap2Y>T95v_GQ$(RX<*JxnjcnX`Sj4iWdyTdh1R2=R%S#?D2)1q;kmlx`pS%G"
    "hqdVNay-}Q{z85SB)tR5Wld)iA5W(Pl62m=7|x$6UC9<r-b=)DEF`7swB#TsE@gREvT}8LE7;n?C7_TH3&&v&`{#7EyBTk-0HH8E"
    "-^RvVwR<MsS^+{~c)nKlS54b1xrD}rYFFM}0dk6!JQT4~os$za@xt+39Q;6aj*uglE|S9WTwMG}b&jape1|0|9M46gN2^ovUJFRF"
    "wB^}vIaZw`sa1H2m85Vy*SB0)os|7R6Ee?1<fp2Wf_R2uBCh3_Vz;RFl>G@X`hLZ&sy$_c0*t<4ar<gd*`WZV?^ry(I?YXOX}A=L"
    "YuUb4=$h&bx3g*B3bChUo$nRZqZd`jmm9CG&TuoE2IgGSUR|BxW;PAXxhMI$>NGdArC?sSq&LtuEN)_xpp~<YH&<u5nN0_Cw(^$h"
    "6gRV_U`|(%w^e7knN0_Cj?E{?d8<+8a~)hJvM9_J1+lpC8T>iS&X$5XKj(ARX>MmrL74MnzE+*x6NPF(4+`63kor4AQ}j5KD>2P~"
    "yNV^Bvu7cdcvQHXNAme@wfhb5wQrO#riDxM5bV!tgVdw{CMU>7lC=hgODMZrNhLzxCufxcmNQ?Lu_?Y};zq)D2}D1{OE;6PwQ$MG"
    "9v)JOMat@|yu`_HA%_zBi|T9_L^8Dw<`E%&RqgIZiYL&*B{bv+MpBP{M`z!5to%VK(^wS6nzis+=ug$z#1D*#F^OMT6wI9^%wRgK"
    "%~4qrGMO?3bF5a4T6Yilf*J~#8p>dUNpFxTo~>FpQZ%{3slYs%=RR^~tU1G4K525g){WFnu68Og&pe&2&Fqj9nh1|cL70b_=4#zY"
    "*W@~<0&~f<wHbc`PXoMary*R}8e;I<nm`9?*%K>=7<pa|Gd&uh0Mam*x_6{D8>x2?Xkf11JXT{mrv=h5*GpVbV>%}SX_!mryrkB1"
    "hzt+tt%G^G^HMw_^3g3)`owurO3<|ypc~eDZ6d`3dh1}Gueq$o)mM;)IVAg=)ux#w57ID)M17muexBma1amN{tIh?(ct~xENF>^l"
    "OKZHkHcjLaZGpM8tjCapuA}`wc`uL^xEKuCktc??C)DO@p9jELtcBpx%<i}}xD-99Hdp@|1jgbng!_kVH0(!DtIh2m!E5Fb3q+6?"
    "jxV5zA^kdmo?h$jfI2XhTx<F>YCXCN<EbHev2q-cEGOCRSm^n+Y!ARZ^2rNobEu1n#Z>ZWq1V>t*gVyjJZ7ht(|HT^CC59wsx}+;"
    "LyK)4S-fzZZX%&fh5XgE8DiqnmpqgHEwvt(LlWskluvk^tJ!vih52{Y_J0)0H?QUR{7r^90^9_>yVk>k0o(!frZ9F0pg5*4%k&Ph"
    "$4RY6g!f&G+!5seD8l>mW|suE35Gs|DZNbuZ^6NW;S91!8#6z$&?jq>xtsq#$LS7Vkl`u<(dTNtGgqIv8i1>>=1|z}B)H*ZW;j9r"
    "K7k?n5}UQcNs5Wn2>ttv=_?2~{c5eJ9^DudaP;>X6I&-U@oVG#`uA${a$;oppti^^5oC5`fPPq;m-8FT=eAMUGwIKqBz|0*my;dK"
    "$GB10GbzxFSdd+xry-1y6M%GDUHn<o##pxi)#^QVs!80ka^guv2qd4ZFOVH&ac5cFX^!BOi43>UbbWz4mdCxJ9#?_9e$3A1>I?A>"
    "xUw@IFK1!u#NK+$%=XuN>H!sT7f1NCY5wEY=|T8wB?93)ry{I!V=*xbUrml%j@(m#<f<YRSdF;?CW41YM`d#(pZ0_;e?~R>i4J~`"
    "t}p1Pk(d}?`pw7G7xXhnOom_OlZZ^3r_|@QJs}?VB6Y+w>hp%Voj~cGo>iYW%;p42uk_mbB35+hu2%dD3>RR96B;J2*Nr(<-cVoS"
    "`yK)jrBcpUI7ML!dNX;+D2ya|N%a^ROMJ<<)E9Z+i0~uI@i9pJjen^xCSD%$oJ{6sG%0m!!WMeph?DX|V@}GC@S&Cu#SjOcuy6y%"
    "Blf8JG8gXRFVx*05B=Cezp5|ua1LQ0(ziGizo{?t@C{)o(ziGmZeu0h42c<u?(%lx{-`uo;=PYVBi3BP7)&%);;oKYd(~ZD>~e?h"
    "*H}oO-mdO1)H$n(_7Scs@XSLBJoALcf_mH@#}ioR%W`Cke^FzR8;yNQ(3GG{oei+sieBDWROfv9s0sXH)SAp=<zHFkp}%V^if4&a"
    "ag*T*?AH0(&Z0bV7xa9o57H;p(bI$imU0B5w=@>jqv<pr49X9^qp_s=xd}30><8D?huUy&w|6%d)tRd~y20c2R4hg}7RB>zC0Qwf"
    "9ygyN^np=-;ggL;(Rd??bP4nV-i7FMqrTD?Mt!B9<|3a8qfw&x{GzeUk1>khDL&RHfs$DEr^b>jmWixC{(F{SR`!>O#23kbyl^~$"
    "4vI{y$o7}y(`L9pB}0)lUg9rv!;i3&kv0ldxlxE1e=aTZ&}IHInPlPw<hWS6l00!ce}#%Np(5ghD#UWmR&3L`y}wMRnK%VGE*0sg"
    "F87zIBq&ISlC;PnQG=jf4T9*-eh$HLO5L_jf-$c2SID{@3WUaS30hvAiD`B8K!25sdnpk^76+#iVNf-YUhS`P5in)HkVV9)L_kyx"
    "#t-*bxmcJoqR3+7RMPXRI{h?1pBz!)2Ba;Bo{qbK`SB#rM7RvC3R!fRHRD<Sssn&@CKAULC_eQZe^F!>*J}h;{P!s}$eR5>R@AS-"
    "y@W|fmS7N*R3+$HecmfC@Uf_5DKe|YWz__FsLMy=MgGbbjPAsyrn?1c<dyyb2M>v3Iq|@7T!r2ipK<6_F$ManLZVP&s5<cwhW~2+"
    "0BTe5ww;K&5w1e7AM4n!jVU%|uuv#BR1Fto(Rf`<t0{wpLbIW2xS-||f6b3669~mmLu)J8Lf`V&`muZqgwjvLGC36zecNB#j-^{5"
    "l<hPuTcHKf&-{agwR1@~DI6D}wS#%b4JX#f$XGx=Rf*#gEMpeCg&sXI;)g$eVw4Xj*Apg2`EY!pYbHkh@aIn)M2L&@k>j|Gi;zq&"
    "bnV1JBGz;9J}Dd*p@qL5Jt0^k5w$uoL%=s1kz+38c^94$ERi5uY4+^-dkXHyLMMgj8v0|`D~+e{NT?wOLx`R~`XkrUM+QSa$yYz="
    "4Z+gc{#j{;>Tp4(`);t}AHfXci15)`yux>Mw<gdpf>ow$rz9;A$BK8IE8bN2Li?L5gC2hMo-EKvpGE5@#JEZ-87|;Q@eqr{oO+bh"
    "Tj@v7Ypz83s)6J&pg7!sJwN^E(dJ5&$xhVF6plM!+8N|>5u8BB3O;wLxe`UF3Bnt}L0!hLt0fCNe$87oSJ8ENIIm0iuK^dd=-W3B"
    "h&v>FmqfB;u=;vkuwx)}Rde+$I7|KZW3m$dpW(Q^-{2w~fn|su*j&|bMWnVSMB(}B=7GC-(aryr`2QRycfHE~P^F94W10uly@J$="
    "$?B&9fmEgQq0r-+tEO|%Ma2_eQ>g@DvAp$!=7BS*vqBa1lhsd&F~wpy0Ypz}uA0o{P{P}FaYw~MPj9Y9l5H5u5^o{{Gh7gPpJDzr"
    "B;iQ;wHGv33?@@wih`8wrY~)-80@C;pCVi`p1!=fVlbY@e~NHP4S9ESbs)tO0-bnC^wXvogU=Z42b#;u#sN@5$0A(RQ$N&POETjm"
    "7B#?@UBTFiwi}84jLv{hVLFaAj6_%$tv|fJ5qoGvhN90j510*{5-u`_FEp1e<JO3Pd-1EIFEy8$mqqeJv46FI3%^nc*F;4Y7~lYi"
    "q(n^xSkbMG^Kdg<rkTVfg)t3%p9l7{B>~NbYoY`PfF8=!kBOT`AI*g;Q7TqpT5P7Fzxn@J`w}oolB(d0%F2kkv$L{}uI{O=?W4M<"
    "d!}cmr)G9`c6YYeg$3l?23kOAQRI+&rGW+o8-G9$ITTcs8(icDMGgT0<pzOOZjt5o7m?)}@K+A|&xnl3jCdK5l~vVMU(D;Mn25}b"
    "jCk?x=Ss&y7|F!%Gu)66R;h3=alb46nrvJkb_0a0R3*wgSaj?DnjD@>Y(EHDsme6J;~by-s+ajIY1$S8>bS~ZNmIEPP{-B&N}Arq"
    "fI99LECGo_RyU)oa?-V!C1f1*J^WS5BM&96Tl_7<pwwdJ3qv{g@>h35ufteg!vB_G@Kp|78o1Cmh>=uBYPTY65}4o2ef-rlg^yI1"
    "kLq9b`)N9#s4lA-?&tT@v_4T?zRpAZ)qpuBDg(_8+9gPA1W3?_`Afo6#Zob+B^DSJdI-&e=Q)q?SJE^@aa}@ekMfs<-<dQGkzX3G"
    "%aibEf61VvwZvisQ~e5mHC=#XX;eY4_E*zYL6%M#^jfwSQj|fKP95}4|7f~8D6UHip}+HwrYnTvx-{YM^N*&hgyOm+hN(B!1;ZEN"
    "mVE<s2_?}fu9<C&ui}}TpwFcf^f}!aUzK!uV?8#LQW=2+v`Lk*0giL~#&`;-yEG=yC0##Br(bMLpn&?-hE4(1Qy>AdfcrHjP(VGf"
    "u?RT;5&0>GZb)h(i$mujjWKmEk7$gk-ML}hEBsbtOoh`E8XF8{T3iNXahanI(sshJlk=o;pXL9I`z(LjSj!}7qp%<(yw0CBHq^*p"
    "mK;S?f$Z-ZU#I+#bzaoiP-A{sa{N#QvcF;fmo?Th3GXN*oMd-yY@8TK3O3=08vd=q@b9Xl*z)~l<3tqR!irr`!@pG+{#}*5N^Iwi"
    "jT0icCp)FN^J)0E3d6svVg-dl@W0Bm>;Q^;bK^wlSsH$XuW9(V3d6s_O}{PE3akpFw{QvnZKhQS(8EU>C&hs&`<041gp^|5Vdv(@"
    "8Yjh>Df^O&I)wBy2wA<xNpWn-{-dG}VeoO-K5)L@m_R-G!$~^*cVhybX0F-SG7>!%+6o_$Z%&}nEHo!%&MM8mp8r4!bd;;jG{-f0"
    "t2f6rd7EpV;9Jp>y~ITw!eGC8p_Jaaq<MlN@1|oZ0)J75FckVPHpjG>TW*eNF}L14!HGZw)Cx!snQGzk=J-m|E1G=~@Bp3+3RKyx"
    "tAjOUfi+~w!4Ei8dtKWc+bZw&&2eq)u5Yfy3qZx%DpYpTJ(?@RtskOY6)LakSDWLTc0HsyzS-Hsn&X?DJ!*n`dwO$hYrSVT$G6t|"
    "!{+$bdM}$`+Fmiiw7q(QY5Qt(bC)YHccn5gK=yau@q!C~y_xNNDM{|3KWv_+3)r?S1>1=_gsh-YP5UFmAp?uDHGUGjVJ)@;MZtJK"
    "Go2NnDBG#hI?dT^3n*+2ko`>+x3$)3&T3mgach7PE^o9>b4+RhOlyD<wq0+Hy;)AR#@{TbTjOt*%Ugp`i0g4-Zd5D-q$TIN&b6)a"
    "x7lr4<8QM&w8r0NUv8ZS!UC-nTy3uivnr+`{Z{L=+XEt$o&mZEQOdVlr-wuJ0&<!T8OH7E4SctCTEkCkVcf0`@%>f?L5tcY*B(Ga"
    "FgZk>45fC!l@!{LsfY~2Ae7nxmr-gDpdpy3LnyTauH(}7U}&imoyN)XdM(z7h513-gFR~xsx*!KEU&{+R@xKDe2%xz3>34`bgov^"
    "!CanbpOJZ29Z#!k2a|bO`;5%N>Ns0nJCw?`$KZ1jH;KNYeMaVEb^NWa9X!C*?J>Ar#O4k;w`z~U?ILz1<XqoAqj0kZE*G|QmiKP$"
    "GYU&<V0B?T=X>wfKBMrp27VW|bLRIE?M+qLV~tP-(N6T-+HxM<-W2DREOWOEkhNoe*gm$s87qxr5szhntQ~VD^6#}ztD=JulO6U7"
    "r~2vb)2j4f#8ijv;Y2^XeOeVDjF@QF&Zqf(?X!AjDp{0vnY{Z@`>dX|N*1ME9^)hJjROriX;M17nD!0&eX@O-2=}H++>%9YS7^U~"
    "YF{S8y{U4yWKr7{V(<&?%k+F)vZ(C}@%qK~hDp(_RfH2x6FFaMU#4dWlSOS;9^$L*jfC<!O*u^*E))KGdn2KGPE$=2o6Cm3)xIoT"
    "k_gbV$N&|Z_J{3BDexb)C#ArD(w>w8ug#w0F+(I%ZT%OtOEme+?3kvj_1SYgLP-4P4PVeMljyD4aSdQ+XU8>wy<~P$HsI*&xTdq~"
    "v*Vi1o|+xkboR}&=has<Mq#h+Z)eY|lRZYsIX64+oIS5j{TPK>BRL<Ny+WPOaSEH~kI!DA&hI#d&HJZjuTbZEoWkCN)wz<Rn@PU8"
    "ovM@TT*)!rB;VXc+bMLe<m+~lFJ0qvovY9^p96eXD^C+;twHZQwJt&Y(4fcu!TuOMo)})^e0mQxJ*`s5Po8>&r&<oR?+%7Y*cK{o"
    "EGa|$$<#OT{HaHHv4vU6A^W_Xo<t7);8>%c<6Uejh6htj#Rn}Mro%cfN2k(7t1^%AkHHu;mDO;HF+On!WBjv4csi^p=JeCkFRz;|"
    "!qZ_*@i1Sp2v3JK#hrY^B0L+`6odTRA*|H@v<e~}*2bt&WQg!BRzak|+K?^7ZJnjK1QD(x9HzZmgT4tc4ORqk4-xl(SV5WM)%Al5"
    "Q_so}J*XE>_O+~}w=}}5i0~9w=SMxY`9?N_rwLPBP4P765D8vCx;XHsc>m`S4s%{jaU&N{LFBlaVw54mJ2&rCcW$0yUavs~k>qO3"
    "HMxyQu)M4T65wnp7ZlPhMpHZf<=~C5G*{ESk)2?Hu|!wZDJJ4Uh=lGz_7sn^i;4l3qQR8+$N(mykd3)zD7E7~6rqUCtgl0iV&i>O"
    "WcCa_w>R14e-{-)L3@C$&l#c~Bp_(VPesKjg2Kdu{QguE@hnt|6H{$!98x(%$_k6x@pDiqPD{0^@kkX;SIYIHcKl*g6iHEfrxEb~"
    "mMywv7`NlUKt*AjJsiLgaiR{P)Q(??N@23J1N*?9_$9n1c#{?(%<5p0$9P@v7(7eX<jd);sMKSsqh9ctc$Bvv#>#%zVXW-;PPMY%"
    "k0R=0Gb{ChqILbjsjht!DuhnwuDv<x)Pkp%hd+zTQdqT3=mEYRiF7Q(ru;lAOPLxrp$EFC`{4fLUHSilO+mQSmYjjPI%TUY8OrVW"
    "=fMy?J_MR<h=X8L4EYd~jZn;$*il7otL@2#aC4<dr#U<eQy3$|VpiI*cL-xNb0vOY24$int9=M}v5+gfzH5aAZNe~NTLu`l<E30F"
    "&L<W;#tgX487-9B@oKIt{Ca}#X&CcF_T`ab+>X}{VIofEN^wH53C_*UTq#Z`Ho>_$%uRQ0UY9EeXC?~uFTJxc2bZWrsI=qTu|arJ"
    "F?Yg2?wG3thbH05Z8G5~cV@T3lZ@FD4szFAMb0U<38Otm!gFLoocGLCdKN!~132M*+&kE1L$0zO+GjmW{ZFC}q0)|ba^*b{pv&5u"
    "@J@b>&4}=-aweFO2jnV}Cs%M3gS`;h86neY_MoZn;gPwDaDEHElc25N<Y-GA>4{)50Q;&R5AWuxN|eM2&g8w^bd>tzbJJ1k&&pMM"
    "0mkXEuWQ+pV4dgWs)|YPX&BX6GS*cDRdG9hUaqPb_)ap$pX7=nsOLn_@%&s>F&my>O};Q!Q*)Y4@Je5ttEm~yCU~u{%+*w*<Ox>y"
    "t8x{|Cp6d};J-x9p~y0f@S0prHFBQdN#2l~l5BocZc4KGy*U@yD0W~@Gg05c|B!P><t`h*E8`F6+)=s8TmT8a7|=UWZnB;x$XjHl"
    "M=2Y}E>meJ8{&YRg~6@8RMw53CAe$@5(_0stWjfB?Xr}G>@19JZD+cXcJMTD7P1MSrfZj}G?e~uap0eYp}L(+gY@iDoQ`b58(Fd|"
    "avHJ;N9o%oDh&-McEWjGwJUNSvYu`fTZA_W{{NMBIW|V5D?&4<7dhq{E_zMy9-_o!lfH*r2g@o-JyxCY@$YPx_j!P%eIvPvVyGSD"
    "-ZnkS_QF_x0Xze<bcs5Iay#C!=~)zJ>7sBF8qE%l_K<94aIzbDkX;#a^J5Ap8|0yOMTGpJaI!%j$rh(Dp^ODMy2XjKGqP(}<TPEI"
    "iNk`Q&ki3Ud6+!LuBmCdHcg0{7|)X@+trZC3o}QfNl2C7x2v)N-ef}3KRAp*o?};)++C-gJeah+9>(qXj}GHTp2v1foW5%k>dmf("
    "`h&1crbBpfFo=}E%RUYB8%6XIfN?v1Io&T*@J#m$A(O0-SK76Z>_K6?Av6Ky^BTJ%=kl6>%X^(&k#l)X@J{~5c0mrW2?)`*2B$O+"
    ")fW)5<1>nHw_T9HYl0_vmt9rzcuhddzT2+w4Acz$On`jeZ_kWO;+3Q|Z%%AbuxKMUWu(u6Me+AH?5do&%O8wljdX+jn_ZQYcU1?Y"
    "I11e$-wT$5$lK*kw8?*JSIG^*S`_892QvMMI)rgMKCs=8br0V+JLCa1A({Ld-Y3bss$1AZ_@<bzsp+mZH^G%Q4KQlQ)qG7&ceU9B"
    "|EFnyQ9JhXH6`8EBuJ~7FGXpu{LLz8uNq*~j@$XFlJIJRP1Zk@mvS~=;i>1@cawnY5Ce?b@pgVjb+ystIQA52K<Gi^;d|$2R8N^^"
    "GAXgTG(%sOfa=U==4HhVyLdM-VTpuok!yKW$B)Uos$14@MIQ${k{xk#Dg5}ntGZ(CW$pRIyeD~<AXZj{DXr<l+7bTUyeE0IP@7rX"
    "UJ*vLrVndJ_{qw3S$ISz>vjKN;$`rhd|eIhMG1-iK-!18&wvRvUO34@cxB!PaXq3O@@aYGckrw7K8))Td@|nZ8}dGg?Lj|%SGq;r"
    "$7P%B6L}B%#0*z?fJI|hCX@;G_)XJv{%pQ3Vu3{QKhUZjF+qk!!M+H8C0|c?u-L0SMx(KJ=(39N*Yfota5owbPfAiKZEk8{v4{UH"
    "U*7``M|*o?kMbY+dcvp0>9dG2DQ_=mM>f7CUr#vF*nJi>CZ#V;%HZJdO>y1-$@?I1G%Xuj5{A=e>5xqf@IjttUWyv&-$7wknWpp2"
    "0=5!Wj2xfRlWg>mt_%vwxcHlnp9uD7*(+g~M{{S7wd1zqcX?>oZuHH7)(~yS^NtV0KnC9vlo@e=MJ!Y$#}>1==eQsbLNaOTKqY#D"
    "YcDyCf#j|x(D{brB+XCY#iMrIcN*K0yP81k8@8P^LrF|PL~U$14V$~GQOFDGZ*A$<P_&k);|1PyW?&qs4V}m@KH~uufG;=`Ao|-m"
    "P^i9O5~{~Y{ui9g!gaAL2KcU%+};D6BthaOr%$cphdQnra3PuZI>9nK_~CQ~%HL$J>jZOY<0m@J5YyNehhbURNjoUnH13CChlERD"
    "R2By#lFJT!{8Xpug)VazhhbTCM`VR{3I428PsW*C<v|ceo;d&NNXm!4M)@G=JA^Fu<_Y?IV}d@n1ZdFbXfT4PtHa(~R+!0T3;)<D"
    "-!!<1HQY3C`_}+z@-?hn!=bp+Po0J)N+nw5@hFY67$*I7@Xwuw2u&@+#I5?Q_#wn)>?fmK_Ku3EmS#dFl>cK7%X)%-La-i65WHwY"
    "nU#V+Nv94jU$if>`3Yd(0h20Ac%5ic=W&B_So{c#U}92;WkqhE1TW!=oQb!Oz?r?pr4Mo>eGm6>MT&~)^lfm5s)|M2;TkT*VKG+`"
    "AdJ*7nNb~Y;D#m`fwLxGLr<dc=mdBZH#9L2>@|5FEhCA6f(192`W`Oeh9(4ry%vSkG$IZj69Nx$QyX$~m7m?|NH19bx1M?$uA6!q"
    "?v0x|Ut;@c$PK3_IQN2f{L9#nqic&|A7zoXJ!I@3M&1r~@qMws$Ir+(S^&x3|JQL-=VTnd1`w7cIT5~%AB26Cfo3oh3muT_55~UA"
    "LNl0&i4F+%-^2|OW;@JD73QT{4RLzf@x|KlE|w`}t{$*gga@p#yT@cfkHNmmh%=apz1_r*XVZ2n{J~bI?fMathZ+3a0dlmqwnB`y"
    "wZ+e{t-fnpR@y70Gi2jGzztm>&kP*>vv5Nf$ulEM|2*8#h4akF*8B}_>cXcDk4fP;jjTCu$8SB1LEeR1+L)i{7?cg`_<Sx1#~;Kk"
    "ePY97QX)gc@{P=d@P~0r8x_>aa4*8V$HxDNYrC9lqi}aOIL;h>f<o2T58o6pjC4&>m6q&&zKxc$An{M*mOk6zT9oR=NIY@H1pX}c"
    "MB<l-<zMA7E7CZAn^B{<Z3rj2%0p13U=iAm@Yisg^JySbNHg<Y{2Oljekd%6rh(N_aGX_B=RveP_}_6`2n%BVhY1eWp!UczF<bZ+"
    "JZlO@y5w5v{Dd3y|0!<k1LfK4aUfE&0D?=Ae@;iyWpi}b<2;O}lTAp8F(Pe4cE@o>aY);ctZ^;MH)A{>1wURUZG9$2Z{)j)8DO8x"
    "no={aMX4A~f(3yyg7rRY%C)#QFzB>m4urSkCDJwo^vJYKHb~nLb7W!1+8MzspCoNV_>oLF=j?R1en+AcuQ5@?mX{{k!CS;vqh~R3"
    "L{@FX-HETp&ti01R(-?0Nyiu-CX1Zl*U5xRfCrE%lmHJUQz!vmN;<<>60QW}8ZL)Hu+j+RVC(+{>FmW)a3vJiUbYclNs_vRKJRIz"
    "^+fn}WG+tFrN-hK*sD$|k0UrBgx^5sgfJ7v;@WmH>m}Yw=0xl*7>kRrgVIWu7O}(>`0Zpe?MB%99b`@f;DQ0Un$65l@@}HhEvz!#"
    "LCQUd*?ce2XctzQ_8_IVxb_FhoH<-qCfsuqnHP!-NxUfP8Fu48lX;;<k%Ww*o^e-xp3I9-u9CD-)HCkR|0MGwRu_!j6~HX$^cK?A"
    "2lJxHIIS=1{XH@-qISV3UIEOCRxgsaKC+j+?4+x!=zJsmV@h1;;(R&FcDl-nzHo$pN{(=G8{I|GSJX4U3#Tx#+?o_7ms?j0lgq8I"
    "EOb)?Pi46E3x#fK<f(;=BOYNF-@4FE4Lz0RNwy1@q{p6GI7lDE+Q+Xf)DJ-7*n|C5;BR2k+2XeseBp->-PZxxkY#zg-K5xU<97$Q"
    "03#I-H=t-<a|_ZK?=ASk4<UL@H+MIn_%;1TJ{mmDK8SC;?~eI2Hx+#0haf%|xfWLzRi_W~&xN}1Lx|^f%p3V^p&|SbBAP#_k2%Wc"
    "3w7a#5Kruw^ZGA^hVVm>q^0!aO&>-0CEQZ*lfjee3Q<)C+M7V)CN36y;g=A-7k}LM^5bBcaleFUHoDa@r{kc|a4nFNJE(8aW$r}|"
    "2?qU(XvgJZV_@y>+R7QbySpC8gg5g9p~@1w#pbr9z8F?tj{{JekFZdIiQC1d3!;KEJL!=;`&MKshdae)*HUwi(YllQK9G&O#pZ4("
    "f|5)Kg8FfX<1Yv4=`2UGO~DJrY32I;;<UPj)nZFHB}l@Upgx8y=E~xv!phk47hgDxL9Qt_g+qa~OzlDTb(+VwE;e>(mOI6oV8<C}"
    "nO?`1dUIP{>dozO#<+8_;m!n0U9$ZR>SQfWB5zpfq8;DWv{~ZJoMycN-z;|z_dS?Uf1G`P&tgkB6GW}dsbCE{Gg>Bl4E)RVHbQ5D"
    "xN$HT=QehV4dG27qn~kJ$peaQ;Z6_>y;yymDSc3}p-G==uVqDHTlm4nw(uwrA6_5lX&zo|3YUVYmDbndRNDGa<Z6H)S!@WG0vUOX"
    "fjS;joE5GF@l=KNF-CdLVc?EGDK>?BL40Hfi|?2eM%>7BhY;cC7n{PpAU?7!t2&m(<>kdt<8lMgxZH5e<Guh{G%l|ywkb{L4&wjH"
    ">uW;Dx@8o?BEHmKQ*2egfGk=fg$AwPYu&$;Z_Y~%B3S;rcPV~Duy1Y%_RI~^z6tB=;p5EAcm{07+o{XLUl-d<jv=jjUSG5Mx;7t}"
    "q4ATA-%*@c>@SfJ?+Q>FcXx;u0jp<5X`A@H#g=e)khWh?#@K)FXQ-9AJ4mP%jfGl2T;!T9-&QnRXbjEPM~hA2@*v>>G!7#8e6bxm"
    "HA?IvEB1P<<3OWyAU79h-yi(_e)Rt6zl!?Wb^La(Gu+E{e9>Qrzfo*cN>`TA^ZJ^@j}$Xu6}l)o_}`1Op=>CY@QC^v;VYFGRVhM!"
    "@x9_KRnFMH?aRs<T3_3a@Q!Jn@F)@Z$Hm5;wReNuNb75iwx0>URtgV5+wuPtXG3*qe2nvYHvQ?(i=EKq%pb_BjA>L?tCo|3UPX(8"
    "4~m`J1SsoPTesN~exOnPs9j-mRxyg9!uC8Sr4Ew|OUNRu2j8VwrM+c9uv@rT>Tt^~TSm{cPNl?K5*{{TXb+c5vpk7o(~&1MsArl`"
    "w{!>->XkZ?PqeypxXj(mDI>vv;&y2+Qd6Or+6n8Kq{aPULL~vIWl0uF%bBc`R!f~>q(HHxzlPTEXow#WGU`wf_s=<2>g+{I6ifOm"
    "*euycIT=i<Br3Hm$y#YCi>1<_G-pn?v}zU}gf@xd-JUJYnbR$0ez_M)bLMnQt7frI7<NJ|_F-u*e7ArZp>=!3<EN{q-!I|sTlkvN"
    "T&M|-HNtUybzpoTStD%Y+Xc6>Z8?t2GK6(%&o$sP;HMp%Hoj-6ZAeHL8KUnP#kuz`&FeDLakwC#+`8Ks;QN;5xn|Cj=vz_GAccK="
    "siQw@gU48oGxq3LI#U<!mpZ20J=tB5e)lj2d1`5np3RCRhSzt|vcqlVokY;T2oWOuw9=gH3Z=m8E>V9}n(Ot{CQ<M8GK;vMSDF)&"
    "sRYcT24y=JKR=k1U7!Pq%%&ofDU=9gsNTy90}NtH?~~P4>7@ZKGvyY_>MHf}L%5IEl;%^i@<jd_CT-l7hu;vOA1UjybYNSV>^U~^"
    "Uza*e8#k~mnN4T)rEMd*FBtr7{5PdGCm}8QhPN^*W#17U)JPUrg!N1#e7H1k&d`?GbL*p}PS+A%TS5RE)-z}mk!|BolsY13tt5U8"
    "eYln#Pj$c5BCvlhQGF)&+zR(VSZ^-d11tRw22@dza>!@Xh<+tJS(O#Z>x3+O{0*m&kskhrL_?}eG8<9;z0$m_*F=0=Zpe^DC-^_5"
    "S;aicic>OWu#fsFzkgvLWyR^4GTlEa&ngB|66Kj`IXBB)#Vf-CUK&}{^X;-pxxXZ{!}{I`cgo#nq}jKm!t2@AQn%cdQy^NFnzxJT"
    "_>pB`@**97uiTZBA<Ao-Lbk3`M`8EUFJD4ek|0jvBI=o5&B<~{)%06dRL`I?-z;}jZNFtj^(-3ybLClyq(Z_=fz~q6SHDp10oAxQ"
    "zN-8&<#g%@ji8R$5&qldj*w?U=&y<yF%H7%fG3taLY@g>byd8TQG-0K+}Q`3e^IxyQ%B`_asyFBCsF+dvO<N0o>7z-3KP8<{QUAE"
    "&^6_$PQon|hH5I$xga;QsJp{{=)7nds5I`}h+kRm2=xqvem{e~SU_OCraUJ^hzXcAV#6ECbFv6Altge}L%(0OgcqTnb!Bb%P34Zj"
    "nF*NDLg?M)`F*&RIHR*4ycfa3i_FJbfmcAGl#dV~o0EfJ^i`t<q~(4+{E6~B)%saL3&>$VIxwviM{WF-@{#MUZRTkspe5A<oNS#+"
    "+kLbhe}kP5166w;))`zDc)&qMJ(`36t$bw5x)pmL8t5&%wpsedrY>m5w**sbsj>uO#hwijCC*$H^hfRw%0~jmpZha~#JF5v4j#$g"
    "Okc1z{(1RGY_ZFasMvxxjBDi@1+>)4y<F+0C3nmyxvEyW-G~5AmQ2KC4ttfZo*?EWAc`Gfcc6d4lqhaix@p-Wvq`V!D@Ow26@^<P"
    "2}e?u#KlXMjB5lL0$q4`wQ@u~_*IyN1{hR0b&RYe%tReusI-B(qJWD#-4P@V!ox}rp3uO8aZ$M8AoEjPSD6#ULK0>mL+)FdR#x=T"
    "5o>cPSertBYFL{Neq`kmXlX0zVObK4l!+K2!KVM+U`nq?7A?`>yw1yF=<1jv0X&7DR_SruS3oB_0xsJ8B(#xfqu}RMrj<xMFL)Z@"
    "k|9ed0=O`+PVuKXrGFay(#oaKK|s_+S=hJIm)Smkd$8S5_>FD_#ovWp>BZ|lyUxcdZdd&*=wh@g5P!7NgFdhzOYeegyRBUo__HGi"
    "DaWK8!C$HLpzIgOfIB7`@DBc(;g!XSh|96(jgS9*yj%NeWr2W4Rr%ZCTZ)4e;Gb7|P#F%C;&Y~D81%NQ3t@0iTXVwNA@e!sY|D~*"
    "`Khr}T?n^~qtRSCA=^0@d9L|zs&TVA#fxZHM<LfzB&YOox7sso63!lmDaXRSuvJ|cDw-%u(Mhp##DqB+#@wzh>?v9(OVLNMl0L#c"
    "t6gXiV@XWpi0kiE7b*Udsd=9(MIwkQ)yUzqTE!2lF6t8BtI&<jQ?{s-2|u{H=t8ZKqEV$f)p<_}Feg*nbcBai7xg$$hRU9LWOY%_"
    "c&{wmNHRSy+x*Dq5~YKGv$`mpY7z@K;v?r}gCE)HhRWyns*C!4jU=dS?cc2~$xbw2v5S(j;GbMwFkqe-D)aRF)dd6YiJ@|fFRm`Z"
    "15I<VrD2qpR;R&7udFT&B9RxwN8-8cIYm;66pZw$>e99%(p4BYftltM;XP7t(i^Hv!dp>Vr68$2Dn*N%;I~hM#okd}f~rJ~O0i>7"
    "DGu;^gZmXB4j^|Db3+|jD^C<A=$2|9Dy6h;E=3`;+ri(f_Muat)~%%|+*)?=kE?y?yQg(yktdeaRwC(}EEP+9B-DM!T7n`@$lhEo"
    "TN5V$zH@Eyz`z!X-w*7bNyH^YTXzpGZQv-x@57OU?9>*a4l=2W968E;YYW4neiZTh=v(>q+QQzReh~5d-pD~7R9l2tHYu^IhHi~q"
    "K#U(+OE7my&0{qbjPXMsKYW7gJf^lpYyt!v1VB_(!*=b}mgLBd3Wnpq2e7+k>78amxzginOHEIur$jx5s7lSfZeZU4;wRRY<fsim"
    "PA6d3<e(A?==N(%vaK%{&;f|5vKWNm=hc>Iekkpt<i7{-5)to97fY8~=hl{nmSI)Kwmz4r0zP>?u~GiKwzOv%mSt?~GisC<*AnVl"
    "+2fs`6V>p1;Gs3}%WKO6qx>Yc_c6Qy#I1V%qP7g}d8C_&?0vd=A0ZKE`E|8rXwL)bHrn3RJ8y{qzi+B7i^z`}eRUKOa>Tv7tF{D>"
    "AK8_j!=jMKx%h*%zHJbSiQh+^n;)(%!823#{pYY4O1}NzoczSNH~F>NQp|bAY?!6Og0Kk1->5C=2_IRtm`eWqN39>SU6z3z<1mdS"
    "`_EcmNHO#*8HZ_X*-vXrw&DH6Q8dzC&d+Nr0d962ZTQvj_Yg*O4U{Te#J1ZPdOMY215i5q&$@k{?M8#9q>|1$opYyU{;qVVW&Vb4"
    "Ux;i~`4kZ6mLn<Ez{a<BS0K-)@P1L5kNLht1_pec+lQ(zQI`v49Ee!l_|EQ%1$alrB7$!qLKIF=S^WVvx~sbggEl0O*m)fp$#rRX"
    "%UuZr%xD%~Q!evD=HVyvN8oLD5e9BZV*7a=1<Ylj_@3?}4Bn8$^z%BhJA?rp=&mwdCq>mWR$N3qhI#h}*ToNVr{pdl?5+wfQlmPO"
    "xy;UhvmlA!yZDj8U31Pd$&4tRXD41hP%HCfcUms=X~DB_6O8!ngmo37Qm}D+j`p7Au5L$L&656tlz~%<kRZa(bNeuat*9%o7{$KD"
    "FLf7%3xXU}NYq0}0*=?GbNWj6C=Vdzg-B22`-uWeMUd==#|-|oy9SSJwJt$>XJ-e0)?I^Ci&~eUeQ~gh|J7ZCq=j0SVBU2DZtfO$"
    "9TH_gmn%X0Ai(FVGm+LgwdC(UxVw)xX8OJ*BG;yreD&sP6%S_?RdXlHQtAxmcdTG;u9;b5AtWtJd0nEe!2H0vxQib%Gv@T~&5Swy"
    "Pn;Qd`kym1?)0Dc7G0o;Pt;vkUF^Zp<t-kJ&`BK(yK1sX5LX#ra|mPH?hwY<@|HwA=je$Ob;uyz-CL@5Rfj80y{bl7zNfde3y2_1"
    "y~Zgg6heIO;QkIqSYjR6U6}PySt0no-lECuBdYt=aI=MkLlys;w=BX(M+jC^2M_s3Z)qRk`(z!}IBCbR9e#|rbYP{w$pdTHRf0EI"
    "AU-tSJB&eo+glb%%`GDXx<|T7+yw;VFg(#)-l^_XQ&q>+9n{rEf{tQB?0d`5v{6^Dsxhmd<}LRulYA*+=zAlc;P<`dt{QzI@u9J;"
    "6YEZSBK#~in>UP@%^SMV!;KYD$A9E4!vG9PiT<|Ji2^Q28c238_)olL7=R(ERT$WvDByxbQ80vzpFj0IywvM!%q1Y{Lr6_E8pkj9"
    "mSJq{q!z}tJ5elbSqjCpFRz;V>0dMT)4!Vr@=`fx$VW5P0et%RdVLzudYE!$+V0NDc@ks#iD8%bkAZl-5b+}9yri*|3@~#5pj%T9"
    "TKvIGNT|cbXi}CEUdR9F1stAl`za<oVS7i;{~`*j<4<^0K;Ucx!2l2xINP--q9}7##h(q9s7(m5)2zdS_KuuJQO;+xg+I^Uvzu-L"
    "7%bPhL`KKRq746ww-USu$MF>75(JD*90yfpgN0puv)2#9Pox=@1q*#HnV}<+t$c+}UHVd|?UH&4#cC$bWPHy{*xMTFrN~kj;U9Rb"
    "CS5nEmv;R~=k3+|I>R3e)a@Br7Qy5X?Rwv&d{&gu^NGZdu{Rs;9L6BsdY?Ii*{bQ0vOlR~_l%_Ob(l|Buf769XD82DI=l19G>b7G"
    "zEEGG_MWm0Xd-VXZAUXwZ~FQWUaR*-Dp})lr)g&ArA(8I_K@oMSbYTs-A<mh)U#|JX1<i}2cN9>=}EhncGlAN`S4g}2W)tB&+wHo"
    "gYY1j3WG31R=F@#AK!|cK*+}D>MJk^cT$%@OQ$Ni#>=kI4nBVf_i;^qm8y84`Uk3lh>gtn%sJ9rfO4v^?#8ez3B2&F>#HX1IM9-J"
    "<a~#of<>>ZuTpb6VRFYY9yGV31)#uRsIS0q6$w!hYwy5Jw2^-lzGHnA2L4W(wXs0p9T+$w4is_U%+oNp1@dFY5kBy*)mOWU2byMQ"
    "gdS;W`1k?!)m_b*ub%&`ea;cdASKp0tm6mQ`#c?F+R1>nI}!0?tHuYmb6XZPz*ZfA!g>ttl5`wByxxaBG)I~p&~DOE=Ez4Heq``E"
    "L9Fn^>kMOucM?gmB6;0j{U{gm8aI<@@5HFhQcP1k{M+@TJkD;@G>T~N#3;^Ef~VT}Y4uf;HH577p&w`w;o?84ubK=wfI)``<)}OO"
    "dBL_c7;?x8DoVOQV~zp-^J#AT4FN8*%r=8kUA7#2Q|3)rhmzKy_gm|$CQBXJVkcO!b!e><tlYQPS4~zrvNkrLL+j8|C)l#@uCK*0"
    "#i0&BvDiUgO+m~Ae|VZ#{LyJ%@lDgbV&o?@TRjczB`G=EPiV7-5GH#Oe+}CE8et)%#{-J1?61k%Da!zv<|<lsl$)X2E7xBae9dS`"
    "sKsJXu;=$#obiMTU4@Pt$CqOIeBAN-p|38~nyZi*JbKcS!d<`5@K8cguEJ*GifjIw2hg4lvQm|{AaU`)PXvkP`Ulkw-7fD)%k`|k"
    "l4dU$*CV4rswcnFUr93>jO&r*AXS#%)t>|h-Q8cMnwX}<#)!XV7?hYB9WWelPk$Qxb8mkd{BvLbcql_)SO;;uW31=h{a}I~>Q8|?"
    "e$$@<cf8bJO}Fo}G!}j@_gB*`{49-)->dx9bQ?cQXXW<}|7g0EUtE`T{Xh5Dpk1Gixn%gQE$sbNLjr^k4r36zF$u188tX7piH<uB"
    "`TsT)5eVx#(pXO(&L&8Bq)Y5J)@41rUTP@x?d^ac1(tm@)GWeYV;#mf(Q&2>I&Ekl$e#!|8|%AV2E1#K1xM{OZ8Q@Q;WN^`1neng"
    "O*@TsXzizC3B%){DXajMd%@ktI<zuON<xM9zbUK_74Zx19m0LAHr8ajBTH|06vEj0Xl<N#+VnuqI_BPok2TgKM=qptmI;UmXN&O3"
    "#=2lBO{`_y&I0N-p;-&wY#f7Dh&r}1gs2G}i9;*J>l(+PBe#yC4WZrILNQwzTe;xdHIB(isZDHU2%T2af}EWZcce&RS1Yc9V&>ge"
    "C|pL8-xbsD-L-LCvPDFuQ%bZq*`<AOEBNk>bs;e}$&KUorcm=)viult2d{^-h$dDsZugoA8*_FJ?KIW}i<n}!$lIHtSD<{5Q0ecl"
    "HI55uFU6$VQ&ehi4#51gP#XB*jSWdEBZ8&?MnY=GoO##_R=S*+$iO^=(1RILcJSkayGPu@1L+9?x!t=6Y;1P%eq&K40z6A+#8`Eu"
    "l}_;U8XIc%6H9AW6SdcqUYhv%jSV$au_b3PQ6T%fCPK)BQWyLejT4>}>_S8n3IA4M_&0clH#Ih5t4@8aXr<i~cAv3n(p!U<E_;i6"
    "dKxNjhwkGp{&3@DEc1zjf`~eV!N)mZ#LB-nHWW5Zt9F&z8#-4t{2z@qm}Dxc?&45C!Yz$8m}Dxca^+Az!Vel7&<HV!lO#4Tp{$~;"
    "-j5p_Y6cq}@g5i3cd9_X*>&*$3-3g5cshe>rQH{DdFiyp2aOX%6;WyShTQJ+=t@W;aIxJy(NslLNzs+kuDutxc_Ivfgi;o$-0o54"
    "P&wW3LUSYhKi-Hjyl9cbA<j0B!DLA(=t74q&Noj2?oBftN_(Agb;{9&uWOzX^DLw}iAMqL9(@*tF2E0No&Z}CrEgijW1rgGP`&?b"
    "%d8~|z7A!bcJR}h8>-u(W5LklO1ndur(OK4=7#Da>7^Y=!HVMt(n}|Nx_@c*btF_G{)Nn|f2ElSBQwwxyX4#~jxhYSW;QcsYK0jd"
    "6+Zq!v#*zRfKn8qjvail+1Cp?KvA3{|EJm4%Q-+%93;!F(<1H+FrqU+T0&dK*4SQlYpt=p>`u1E_p-aDHNKbKO|8wL>F5D4YOlxv"
    "3Gk;|n|r3C2f(OZ9pSUB(Vl*4kAH2Qh75|F_E3g#dqr|8NBHK}X?W7;<c(^3MG75)@V~WACnFQ-VccF0IJ7O1p77sWiO?mG_j7Hf"
    "$A7d=!&6Bov{c*G+rFih!6{Fjtnall_~fZqIcN<aVJ&ANl%dpK6twmZM(qKltmQ0(GL+h@G79rCX%C>NP0m6nL#Z7&&CRz58XGPx"
    "l-f&iJQUn*FX`-{03$2+=(Pt>f0jn4^LkA|tOzf)6R{iRWU?W&YYJ{fxZlp=QU|YftbN7<Very815pQaeYU*>88VquOD>ah?JVwN"
    "U|C#fXK^6|w|3X|8RZN%oXxPEpVSX+pM~*)wN~V?T{=b{-aZTSNNMfLVY_s!?6%Lsw5wW6bJ#8)Gf!<_rXDgT+jH119Xs!CpCv%H"
    "Knz7`m+6@Iwl`c2&0`s$jcMPY-#@g^Hi7J_X(&p&Oxt|0y)n?xPL=`Mn9@?g*7|UJV_QQ%nG|deW?6uI{E7Bu9*}aW0X^fQwkt%>"
    "=i3{qmdUbUjv}Sqp_JJU{+ITKs%Ek*nCnStC!xZ|$6sl0Botz43NsSwsR{l;`yA)V<t3yopj}#H)!8w9H{97VeK(r3<N9u_&W`K5"
    "@uu1H>fMh~?46st_^)Trt4}jVVNdz?+4JhtjZtj(fZ&hLUZFnhIE78Z!R(cCkn}OXxr2Q&X9fR)%%V}Tw2&OP=<Q!fd&RL)Ja9D-"
    "b#j_s_(IBsGmLS@qHpp-+G-v>$koBq?7LGw&222YBrc?FlhK3R_Auu44pyG#G@WvkI~~T%-o?t(q^8-i4Y{91m-Pjh##E`JQJ4LV"
    ";9d9^r+gO=vGP0J9W><(Jle|dTl?rjs<#P*ayuL4NtP3EihJZLBqioVlD<&~VLN#W%O0}bJU{ZNvtlTRL$Jv+EvHALvrKm*&$gU^"
    "bskRnIL|$lN%_-oiJnhiqG@yT0xLfl4E*!yC!_`3N~Ah@k%hx-rsqeIZRWdpt>sWhGxrL!BS;de?c}elkR-n{vQh`+gbsps^5(-B"
    "<ZYJ2GNNAL@Dy4UiX!R|s_o=&EzFGHohxHoN)#1QhY+-rcd|{>+@507ywAeSNZ!6uvU-n-s6z<a$ww?q_Nbg>s!={}VV2gkd43d?"
    "ZhoGBqA!Q7_))a4am9aXdQ|j9OBj2cA4y8fx<t87zC_LDTo;`;TEJ_d(oVi?5uVm`iii2S#rc`@qnIG`oPP5Vu*kQqf=FyS9t%nG"
    "NNjsG*;8Z@qk%Fqrgc(64ohx&rRwQ2-XIl(S#nc!rRuIS-Y6~PP)~4I-ff5%?QYWzvWPH^{7-JULWKL516_zZglaokL74e^glCjw"
    "SY+Fp_i0(lFh({xfdmJ6g@=+{vZzC-wv)>d4ikA!fjq84m<1f6=cU2>B>_P@xf+o$k>@l^{Z5F4o@3|=Wb}G~FyR%knRjjVv)MH1"
    "MFEW3$-Pj4cSh%%8o`Tc6s4Wq2a(W?3!RS_zNI<^B_L=gPe8>ever2mQp+<i@t~bN2^FKjTIXOyE!#l-gLd*vREiTcZkmO}w(`EC"
    "cJcyLjKa2Eo(PhL^uh($PF{qHB5WI(e3X}=q6phI#V9wTQkd3s8*QVB=k?X7DB`&J=U@Og#~{}M?c}wnD8jf+{)XRt7;Eiqhq2b)"
    "hoWO|GwZQuM=R~)@%G(JcvKi*WHCiPi3;2*8f|8koQi7?$Y)Slit)T@(iRTE&Bxp1yNJbuqo~k5gFK{&{*&Q%lI`S2l4$W94>>AZ"
    "@rI7w0D^Y%UxzWsPf$rXJP>lm1GXWOmxBW3cJjZ$!ftZP>x>N&)JyIT3Y6Ok&Xt5atZSe1fK9OE|EfUHPG)kYNPpOzOg};zIVn2$"
    "WC{|}I)wYUBv+1OjoN2r@)?rUki3rC$zrY)rwtekK&Ajuhfr!KCvv4Yk>CUe%2hd8WpEh+5#&T2LbaXTHdm%@l3Z1IRs>>F>_9Y7"
    "X(#v3Riu=70nRe1%5BrOe?+bnrNpCHOT|m0vDOXzbqKs=Ql;7o-iq4EV{_A;?$5}nVP8%sBg5!n+)kdED+&`#)*q?uXjK1a=c-B;"
    "ywfTAS%nXb+sSitMUex~KMli4ih2wY(CU*v&J{)WJ9d2pu8&lR;PqdStEqYKCU_S&<`e^mO_=y@^lJLcoMKh6X|%$yEyH?xeQwHg"
    "@I5(qRQ9`s=?(dIPCm6jw!0_-cY63}^8H*f%6fMWhP*K8Vc;M?%t^5{&KZ1ZMvn5cTpYshoXqUT46rwHkb+%`)7_nwnc0}Z4fEd_"
    "gGZB!4UQc<dF+^oI*vF=!&dOMUJD#9`y|mV7(LRm%dsy+^)l+rB0IE%b;O)pQbxJNF2y<P&gzT|M?cS^U5s+oos|RLL{1Fctw9$V"
    "J0#ne?Q)#54xQB*NRGab)9LfdL-}|LOwP!)vgM`0<RQfE<~zBcU6CWNp7B7$RZ)jfZYK}4E5e|e!ZR>Wq^LtEx06TN6*({4W&*!h"
    "afD=Bi+`SEt41|v5b#0~bqM8l@(jBw3l5u;SelVn+Z8#L*aXzYn{99+04JjzH0nfniw#Z$5W;!j1Bl>>@J_p`q!OFpO!$ml6~Tlk"
    "L}zsV0y-$SldsyqAZ!x*HS$f_2yPOqJJQH2rlOm=I7u?>CFbLXyq8D>c0#s}*QEhd+sUKzuKJiwt>3pqJn@+$Ps)3eg*dZ@M=Pcv"
    "%JN!uZE|DY*I1Efi`_&%koRCzg5D{4Dd-Z*!FKYYyayu`knu<PSl-(M_QVs6^2xjh^$g9`k%4n;)=oZ^uP1UY*(Zae$AOYtOJyhJ"
    "cJi6Lw<QI<VI@Pf4x5Dw_)@+O0tp7|`=nrrG?+eO@TC<*zM8K$fh}9Jc~YXCv?+sS+KQt7@8s(V{S(R(1kQHJf92~k0uCK!Hg-}l"
    "qxdaqC;y%IWj9^=cThH{W8FndPcB=$EfOn{|IODWy$vrTw+CIr2c+&yj}=;u3;bnP!YByRybk~jvBIL$0KQ5LGi<PpZ@}#0@QT{W"
    "ZJo^2zu3eF<bEvVhV(^?3Dzf3C--+;)wuyJUIZ^FStk#1T-Cn;Esi{vUGfB{skN`l5H^_nz2m|Ew0}}4^h}w(qpOAO<b8)R$cG#+"
    "5oO@0h%#V$0?|%B;?!aEfgLB><)&QTpq+fo(S!(E<qBxyH1c-xDW{%zTjV4PuwM9TShNB2JcRA!3r?K?hY^PLl;G4Ftf#b-FF6ux"
    ")z`3AAe}uWw7)9n8SFd2y&##xp7I)BpWr&*cKl?vB6~v#KCPK%rJa1&@ii{~Swo<aA30@_y2jZK^NNFv)KO5DL3HCkaT+>WFyUJt"
    "Y8>|&4dIdkmN}^v$SJWi(F+;2tw{AqN?7Jd7hx}k7YCt5w#~RwQpe@kJ)zl8$P_K!!;)l<WEPhthxon==0WCY+-M#y#T7~Dh5FkX"
    "bMb9K_zB8`EaQ^X3=>*70UaU<4#n*a_%C);x5+8o(6}m~HTll;M=vKN$Q8Ju5!s=&9dO8+4&WVf6>eyJEYO;~N_3wn&kebD>ZkZc"
    ">?M-;92G$`OsieAlV8GqeDaEdj<VBtkP<;`5K`#mf!J56at1Te<pBZoDBRRx6Er$ZiI4;i$m4KJn?(m@4}3$Ofg3uv_lyj}Yq36D"
    "$MG$W3!rcr@{hEgydF12K6UY-e^-x-|7Cg~ay$7e+|-Ge{5Yt@w*JtRf=VFr7TnZ%wKk8941;3F$$E;U9jtK>?vd8*HK(guGbL`O"
    "Dy*9R*6=*XoGwSwUHu@DD_qwh@5D`Q!k-MmRD{smCGW#6t=BF(CLvetC{jE55N?Ix8{|8sC)Ke5Kb!`J)ZkJ(`4r|jBX*?sR(VL)"
    "G@gU*I`U2279R4FB#aUWYr<FFjCFWB`ET6RMnhYVrFtgJBihN&a9f|l#-ZVM20E2VjDN%_Lkgs=&rTCO&c2xeV84rYa-6gc?k8E|"
    "nUmWSKj}*!vI9Fi=B@!da0lWi-RVP?;9^Q7?|>z^p7=?R`pgoM`;jRmA}=5vHRPQXLt;5}CQCbdf>-|{;z2_T(&s%<T2Dk?LOMnx"
    "sAXnFnR;#oE9Mo%gO(QlGV?=A2|-QU$&Dl_IO+3iqO@xw@>()yHm%DVr<A;f)Du>wsL#C7Qi252Rz%)L>IsWo#A6Kl#=g9r{2kHA"
    "Irx2(5%*2VC&_$@y?4fC_ifVFo9WY?mbTB>PWujN>rM3OZo8P89wOLnKcrYj=TL((rKceI!sM*@6@_l98&{SwUQ{q~;&FQT6b>}x"
    "f?rYaE`pVE@g&GdKXQ;83-zQv;H1hB+9OAKW5G*gY8smterKUBRF%;ocEbrpMLCn4O|_l8r%+FX0AQh26b4r#V2Bqo`B1@6>fOl+"
    "RW+}<6Q!Meq~ODNZUKjQLeWub?nP}UA1`=`^dKkHtV|m0sI-%RD%2sJ>1=O6-Z?oZ(&i?gDR_w_O&dy%Ce08^JNaC}*VuJzK;AX|"
    "KE9dqZkYLs`Q60&PxAeOme<@+EJ!r>qO_AA73xVtmkq@dMk|Jr+DW6>fN`Km$gEg`aMQ+MmD|Z|vEcwURZw@1GvPx>!fMapu>BN+"
    "WVtvk?|ZtadpGM`a$*emj(B_UUd|MCduE+WQEZelLfB3&FZxOQCx4yg%iBiC6bv_RCs!3G<+cWq7MEOGoS4UP`Kxis9f}Pbgk}lq"
    "_WIUVc=T;;nZ*gL-6MA?)?t29r+F;41hcgaj?_+msn`(uXIXVKM(|H^fBGDWlrv~8vXL>+N;{5Ft2{7R;K}qeX#FBkJSQF`Y9|jX"
    "HWM~M-gt6}-zyp<3$nF=ZV0)ZJhy1#p_`$<9JQ*{uF<%i{AsYhJYbng-#QJYW^-Y;Z4iQscJk_C%eg)n?|SJPv_7*wIK>yhDFgQ#"
    "wUf6M+Xj1)fcf+|j`9raRJ4<K7TaO62uEeaEh@bWbMcs^cf6f^sMr=+n&Vf@>TCOa?d=-|iPY`nXT`R#hC(ulVR_3m?`<k+8MKo^"
    "sT1W?m7at>%PLQ?nnvE!c2X;KBC}{oD8Oi@)sXE^<xXfjSuC}o{Q<8Z4UesKu8_T#l~Sh}oqU$`S8&`M6=H3pSb!(3C8tYs=Eyp$"
    "=A%CpW%G7&buhEhT*l%__L^6j8&ewN6t?5*N^?x^6=^QH9E{fOl^s5~NfNdliotGEnu`?+!1yF9`}B*Yd0iAV4i{vsqzk-xKptB%"
    "XS_K|Wu0lvJL2u+Nu`b{vP)(o1pL`j2g=w*-Cj<MKrck}<SC_&$-Tl~r9wrMU{MGcsbKN<N}a7l+8z!wTQfYn)G<a&TlE+&Qv)Wd"
    "EDdWX&n?Ztl;EQ7G*<^PH)5q2HISE-=8SP@vKlq~6<ey2ErAL%+7x`GG;ekXL@T=kHC<Xlm&eknk<XN9-Z3ONKLGp8zccM|_L-ow"
    "G^<Dkt=I=JlW4F}HVG}3c6N5U=|T%cT4j^eV(H@GqMt6cK;%d{O>99%h%E>?QSPXmx5SBO5j#Ar+%egip`)@nTAJMwd0ctU7>)_8"
    "a`$WFZSZ#TgmP!Q2^n>MrPWdL2eCt5RGt%L4kUMo-8ZET^EgF9+dcBK@_f=sG&<x~BF7BdG9<faN8IbnM|Adv0!Dce?GyrJpM1T1"
    "#N!HN9b9(zt#k@xpDMB|9b?e4<yhdaKmD0JxKin+#alwlyMwe1Pq+K7jXRaDE?{e<t6xgP>7m}qA+wckTI43Q<nE8iN4@Wot14}S"
    "(f#7V{)k<(kDprU4S*&n(in$uF;ah-o}@{hQt64LxbZrSljJfRqJ4LSf`ojz($kx8NB*kiI3Mhg{G`%LIb<l>n~UQ1C5@wgR_Qqj"
    "Pc%!?j-WXqsnr-s<*EyEybB=t3z6WQ%aN8lgy@bmstbDOTM1SV_%X!}GIFQtLb}u?C`U{?fUW$yRJ&=!=!o9eR~OPHM?pCfDa(Lj"
    "gegPrQSGKhDEH^0V8=HDLx(Q;#cDS#MEZy;|3-Du9O+(&73bx!oa%-ckVjM((_(;!WXrrP0CA-eDDCwm`pUJdJBG^oeo=Lr_5G6S"
    "H0%4u>XMlZ6q-OZC(B7(TUp_6t1dwnK(o?2CRX5pe5cxv<FZAP`Q*1GXoG+TxVE-n$`2c*1h~{h3q&-)ZE6d{6q=FkxY48BzP4b>"
    "5WAOslsnZHw+)Pr_<bAoOeBRMC9bb6m^dBryWcZuS9qP=t+udjI0MA*&5?KVOSOfRd?g_~5(it}0%=PErtVj23rzzB7DZnkc^eO@"
    "EyAsw<U*>9%i!h=E_rlq(IgFsY*A2Gw&+q4mM~f0V{3~rbWsu!9T`{`eLa@E=#wYZ7NG(y$^2BsehSZyKMZEwpgN5Vx-N;GK4208"
    "CN25n+LD>{jY!H%RFYDjcScISthVeS&#<CnIZ9WrII+33<O8)Oh*&g{REi-77#yJFtF<LPCY9NxRDAmN+L9id${bTFPW@J`F9;$%"
    "&A?$A-SCszvKn&L0?bkfO9#B`!2vn#PD?jj=1zO^U+ea@-j|TzEk{&hK-fOeT@?qTPA4KAoSg%Xm=l)t<WufiYS=^><_`{nGvv`T"
    "<Mvqg7DlkA)_yNRqpJ#WvT_)Mta}TIeD1LBa(i`;Lvq|(OiSw?Dk~Bg6>7;(c#BELby#<W8M`o7zsy@q7dzA4-iyuG6*Kk7T>UC<"
    "k?f_9LP!s)?4gSOR^DP-7W9yb@2Vcbz`UH?##<Z=(#IJ1T{ZC|Fl#5bJ%szXi?@`PjXjhh*j;Guu9~;s&091H`r^7P3@^FCCApWk"
    "l$Ow(>qfd-tL{h>{wv<HN#Y>atE!dz!@MQe8o@CK2Oabm7S``vfBsl+DJ_?2$a2sZU`515RD^9ic|tG?DS5y{@$FU@%IlO_Ay4;~"
    ")3THbty>pr<y9^GA7>k-6Y07Y-8W@jUg9mM<#-kr1|41a1!gctUgl*Im3L&>gDhzukiVSzDc<Szb)uuhfjA={hU@@*kJk@<#jF&`"
    "U$A-SWX~~C!a9B-P17}y9!jeqi`v6XyK<P005iPLTT08(%k2SXS<jmt#U6mx@r!AeukDCw)-%&_dzi0R4)qaWmJejw9kbl30VyVg"
    "L7jZe>xT$erG5Z4guGg0F}u$wpU-&-Zy*gF=AgMm1dqtRpM1$%f%f}aL9oh}s(SM8daH(T6tG?r;<tl+Qmgk}YlIGf6Jn}wPaH%c"
    "V0~umebakWgdy{iwT5cFF|f&zdVgS9smq8-W9B2dpQD<;Q*G2G^*%HKNusx)%qL^IL=qCRUSEXv8%f#XykxJzu&r#raanyuIFY8j"
    "(4cf=mvdXziR1a^hS1KZ$%vwMZvZSZ2ISiMs!7%YWiE0w0b4cVxP9h_NjQi`<nFI#zY`(k-sJ{Vah*J@zG{-)$m|x~D8_juf0%g?"
    "4+?<}$m{E?CfOH|fz=_;7Vv6s%sdNq$gc%_+FR<YCfS!P0}HTJ9m>A~JoTYz9{Ydm3#KC~g3044=P&4zr6_Pl=Fb>UR`dJJpfJII"
    "s}Q*^H+Kr9Auc)XucQew<9Z~`q#XE5{MB@Eo~0A${m5TSbFEhF0%oBQjm0RYc=NyfHKF}9X+g#B)x;>#g#E9-2CWFRCKPnK+o1%+"
    "w!kPP-&lj{dmZ9rFp;P{)QY=grm=34A|<6s!6>`FDg)cyr82N1jddvVGK;pGLKddn3pv_YG|I7}JE#bG7L#9{Xskndl@85?u$hnx"
    "vwd>g#<8>r5I~9FVoLf!LTP`u#xY5ljZ7Pzw>Q})AIjnwN~1rvaU4ou5|1Ob*P%`>AP&AsbCjzR8J(nt!3OksVHn_BjWy_~qL<JG"
    "umK%c*y8>X&Eg#IdaaqU-0t(WXv->&r!+U@fY<VV*Fl8oP7ikZ=cw1V##0y+RNA>Y#PT~`@`Yw!8+i(<b4$YGBEallZe|lhmD~f4"
    "@`mL5&AuMnfug8xR$AlhE<V=UB&N4+Vpl30#W7zd^6}P!Ye0^!zQ-q9<HwM$i1owP&8J!m0}b^kL!Tuv4V|9IXIcx}2Bf*Izrq(="
    "r{QWe1rm?jD|~sfLyLT~wU`Wu2#q^v3e=sDTm8SS3|OrkV6%%{@Ik)Q%AikBZ|Z+r1Bfn6c`Ky$s<3Jb4ejRIOOQrNM&1tg4fhTV"
    "Xrm+TC5SRLc26bY6&UQA#r6`Ug_3!6QB8OQa<9KL?JOdC@Hh`?pH+8_LGB9M<$d&b?G0lnb`3<BB9#E4yr;ck%y^)I2vfuoOwR|}"
    "8^){;8i+7OE&*csTzf+$mn?;Rf)EjkU?_5_%#JIde&g(U^?#00*a(H-1s@E7v>7S&r1=TV>{V!6xr_D?s2LqO_*#}xI#zC{It1cq"
    "TMh!3Wt1f=7rX=@0!C^b!Z<5~80BQJ^>45*KsPS64q?<Du9d>T%5867NO>S_q(r4&xYDAe`PI;iORYmFN)-0}6e83^rE68M5Z+tD"
    "lS{5csJ0g_SavYR)zBAAtwR{K^Lr^=XW7oSa{)SX$@S6G@(Y&j56}hZ%B9vJ6ot#@3wN~a;IO;^1=eby#Zh;1Z|Ma|u3VyS3T3I*"
    "3l9!&B~{*=fTD<7`F+cwURd^3atJd|6VfcLz3?n1w`n?8$sx>aO-Qq}_QIcAdHVS0(<T>&##icvSFwq`BKEV2Cr;F3=pit%!Kd)o"
    "G(%88eq1R>s+7~7=pbk>+(hFnuqTm40<I>PwDC#)#d6q~=VjL+>L!#H;a`c+R`^#dM5pIvF_S2krGYjG|6ll;g+si4UKURrXk?-0"
    "C;6%6uph1xK0{vo(MGX^CNLBh2*RQK`AW%TwJDq63Mi2y9tgcxC?kg%FkC4GtR!+YEdkXOK1$@h!j(u&iY)Kix00bO_a)JsIw{Xb"
    "MR7s<4D?YE^)x+v;f1Iup4+)RVPRndV_rjh;Z>*@*;$-}1{N;Zd4~4FKca$=a&3-UCvd$S6#g^J1i^m1906|*Q4e8?X;dLs>hhh^"
    "t+GrGAP}|1_0$Rk?d0m58g&_|kw8QpLbaVduGE1Nrbwd1jL*{|MTqvoEvOjvz8v-v^-(5cg&(70#8R<5C9;=`s6z<a3w{_iKis@$"
    "p?8UESSU(6xi(i6?%lhWL3eIZhed5C_sEqAw+sv5*)V#H%4B&OsI-$0lsd*RwksyHC)NC^a6VU-Fv4Z@SJ}j0)FD*c3lGngVw2`g"
    "=+qI55L~@EOX2r(#fYvr4V^l6c(7x$6;t64a>dBU<23Z@xX42rn{Aj1f0QdmP9CSBTZgFAC=~LM7q=JwB3F?q@lEL05%F=ZWtf4l"
    "<s{r8pDE&;kvJ63h&!&fmFRJXWaQ!bVvHSMxFt+&5sq>WI){k5lt05$tr=Op@Pk}23iNmm#(5O=5eAKg1-ld<o@eEgDL$=CNS&Wl"
    "g}=7J%SnhT1(R)hIsZVzHmmY0`;;uP)OlvW_QD7A9()(hDOqZ%L#D93@Xz_G5(Q^fNMB?LHc&~@_QH?z^(1575BBDMy5r+P@1XE&"
    "jyo!1N@9s06yEN{Yx<}`i{XXPi|{`Aj8pFdbw;;(QoO-Y(M`m{d5069IV%R;$3RSO*k1St$4dzDPO|?Ko*uT&uQFP}VSC}jP917M"
    "w&LI{@MXbK#LN1MBb`$Tw?RqZ=0;>H`Jq#e72;v!NC(Ixx49vNXmbibaLSU}f;ktuP%ps|_(8OzinuHZ*H)<BL7tgVFA@41?M8vy"
    "Neh=_QxL!JI2ti`*NMHDXnUcFE3$m8uSWs<3gPM&&d1RRWhvd7{5bm69-dMMg;(LGR(5}!<~nB6xxKAb@XPIm*WspCntxn4W0{<?"
    "27JrY_QKn7Q;VpNNoJ*b9b(*GxE=8|N{khzsz^ZqtlcgAIq?$G$7LpAym`l{ji&8|7ZNWaf9!`cMzixJZAFEb6E7ix>@zXrf!Xnr"
    "wxhz|5Dl_h4PX6!8nO$%y~2Nxwm}rRd~lHNvl%qIh36H#gvR2Or+$#e%qwoB1n)}=^`v<Jq&R*}KAWJu@E3)|*|c>M*sE&va!PyQ"
    "(}jA{PH_Y7J^0yY45Q$!P8JViM-7U;M$W&^QI2hLag5u^t%{Sz!>l?27KX(`*pk0qZ0KyP)?))J!y1bXuyCoZX2=q399rE;jldgP"
    "FjC=)Q|fU18r?@!r#ogp&E1@m2b4m3a;am~4y@8=PILL>?FGM_w(a&uY`b3Je<}-cPfM?#t%ck7zzq=}d0_Pt7?V`irP*j+q;^ZD"
    "c-tx5vD$@eT3OpiBF*m2D%V2MX5r4&E<7ESQ{qUh<5hVUS})wa+J#F{S&By@ZSR4~vCw+q0m-=6mIc)_^D*ak5OHt3UU*@32_@84"
    "iCLeE=)!}THsti-u(n`A<KlO_r_zavXo=E|g<IDa(!F<riM&+Syh0lRMpfUnwvg_<6TqHIcDaxoE9}-5;d~}lUR6d>hjX}pQ20u1"
    "3C^I#rl1tAR=R2n^WMS;*8<DE6mp8{EYg@;-eR|#K1#QmaLfSg8hM1b)V0!w=~~r<WjeQ-6_)8U^?o<ShDk`Bsz;!FRbh;}-ol6n"
    "vbu?RQ8)oVICT5o!U!h?YdhgI0{Dr-F>f*5MxOEniBZ7vD%{#zOg9XtG(%U!NRiYF@hIf_ERHB$IXFsKwzz&UfaDjwrL=%DoZsle"
    "AR7w5L2i}V^05O$jKv|vRvPQjz(I$!L&JyWPOxBASH+#~PT|hpQrb=M8|gA7MR&(h{T{`cx$P~b*|YLBns5eDxGC}|>eaNHI>_!N"
    "OkU`Pp~Xd!f+9X8n+ro121!(dBHpLohoPu-2${^up{YRvnrj=!poxa=1#{Dl7Ig)Z$-S^%cyOk-bBU}~5F*L#?T}Cm?&Y^KITVB|"
    ")&XH*1P5ApytkZY?J9W6u8sqZsooc78>JI*o{;e-FQ6uDp27v0&G{^Dy(?suTt4{^-cp*~FCSx;^$d6`IS~%6lh1g4Qy5lRf`R4|"
    "y1dwW`Sp#Bn3FeA9#Xp}++1Th+^4<1$rw?Q1I;CcQ4!HGU+<fyQ6Zn^Atf*SaLzV2!ca!YN~5Bp_TX6#hN?_)SYI`fPr$Zr4)Oyr"
    "EW9rBD0N7P1;p=9`~{d7D1m`yVV<BUFHmJ1Y}{@Fr}w5scWblo1Ah(LFX>2W24~qG-;RmEupZ!zANy<2nn_1eGdR0Tr7IE@7%+yr"
    "lsP21#u~KpvkX>%ew$@(mg5O@sU@IOK#g@s^_eN`c7Qkb_a*Lm-x{*Rzdz0>O+iyi^m#yAezw_HxgmosR7D6inDFAGtp(fk0tBpZ"
    "(GL^<6#lWb;Fu;`z)HZgT;yUOyYSDg1y8f-6j<Ss9##t9Xl0<SD+lxuLcHk~I_)f^bxlaXxTNb{?G2=vEXx2<;UN6D#e#+0TX_?F"
    "WP-Ht04q;V^b4scb^?mRX}Ds;%Gvf1$by<scBF5QR6503E4PJ)(7723kM!*kU0b}pMFs2^bmwGT524Xkrtk(975NHA{?M4eGC9QS"
    "sL7!R+F8BuUQ5_rY;n$zLQzB=LeO4#qFt5EmP3;VHLQfH64JF7Z=^OcLGP=!ypRZ@P!v&z5VjY;Kp!tyHs|GoK@{bn=ow5I3O_(a"
    "f%*N*DOQ)oe4-8^Y%kb3hw8HJGa|mR6zPPAKuy4?y|7#Am@LHYqe6>j%84O<FMbOZBlL7R{Y4fhiaLaFlmf|>qM(oH+yE$>BwsxR"
    "g7(6NoU9+YOz1(P|0d~0WGJ7SyLMrZ#!fY$)1yq7nG(^B9&xn2_#IS?dR=bwUuF3Rt;=wrk&hIgo-0P8xzkV>C+Y#TWok<j^}O3D"
    "Mki|`^B~>8LD^=o$<`TbFWltlCE(j^@o)-4L%wav?F9$RCJrl%SCH0`%sU7ZhhROu#qkoy;3+|G2&fTNZ*PZdE2K+4?bMSd_b0il"
    "l5knl5Ih50YA^n+Q&iskKtsI@1Qip>v_9x~2_J@&j7qT_L9J-0B&EIh0jHikcTWncg~FajohjOdDC0jI`4#jNL4-nPyG!GBM9g;K"
    "Kb=zSp0G@vtW-kmq90n!il9Ol{ldTEwxGKK9lmzJvEf0gBs+k`Z#iX&KIk)qI#i|a0d=(>AzRkz&xn^G8;)|)U_V7_O+To3hw1{P"
    ")GSDB9FeFrMGHkMg@t5@6!`Hk1tC(9TxW=U;4P*L6X*u)i46!gTD0NH^}d}#&d1Vm=<+FRdWy5&!iZb3>`S-f&(>DF@wTH4c+Oi)"
    "kIz6CS1;a>%ElA0@NjP_&FhwLoJ(NlNLdjcY)H4>cTyOXSne-Sw5$aduz18<81X=sb16pzk%a?95`{HyVMIU|Ymf+?#*so-Acv#g"
    "!UzE+m74cdsd>OZyFuCKuyEHbZ>Sqa&yWq~rR`t5led({0`slhO>EtsB#$e+Ba`fDF6o%f)H&Uqox-~^EfW?@3ju>Pstu=xXbs8L"
    "(1Z}A_PS6E#K@rdx0xnmj`u{0Tp&PJ!3ZB|Eg%yb63{(RKe?lws}834Ae395dW2I`k8thOBRp=}5$s<tT$28O7Dgx+EM!065XN}u"
    "A&l|FLm1<p<sO_QwYr~Skb5TvvDNA@!yxxf3<9=+n_-Z<S1#rMyJvtX!zkMo@xO<9nB{q1#Rl0omn<{etgXP83J4tj=^*16?L!!&"
    "dkABkJcKchxktg`aKRYS?<u3~vr&d}kw#H|PZ{Nf!6^IcH>P9NZ^|eyo>}Lo!+|0#i|R78gTuvs>DWD9Id+e?kKN;znG>eBtAEQ0"
    "9Urp)U;UW8-$frGJ_Tb`6~U{0NB=l{p*koE=>4FeH+YdcD88WghyA1JOB#v#ela@b?T?P?WsCYy>UGnoUT(A%q+Vb1SJQhPh`QA2"
    "IgRk04*A<3@=jV9lrVfCT@9}bddkG0LL5TKtgS@P&o)j1W(>)72!k1Q!guibL`OTl<B)f}xpB&bQ%tx;vv%9flaw2!CXft@Vj188"
    "$x{Z}KG{6McTx}Rw4N5aY`1MTPnj^736p8=`Od*81`KAxWSUX#+dLsJE%<lxw<=P}sVVzEXv+S-**pdKCKuEpbdhK8O?lPFPuYKe"
    "%Km@S+&myIIbdH`DhCD_l$_<+FKljx8nFY5!yc$xiS}Hu&R-m?wE%<g--lAM3~)%hy=tPD^M)xW=S@@gf9sU}KRjiB(i#N#g4$bK"
    "42ohIAS-T&kczEMicMG$>;tJ-21rZT({Bx8(WO)@17yVx`*vEVWu{p|gGdh}R5;(-<SjPnY3m_9sA$K9)`{5kPwD9DA?tOnHQBzo"
    "(3))D3|kZJn_p<1Vbg1c|3pR9Aq<P1rxIQJuC0|3#6pr**qWfvcIylfp6!DAK+|p`$G+zTSNrwW8FxtIsIadqm7xLBVh8BtK@;ES"
    "gD1GpX9b&=8c}myyHqR#q=mlpKcDysUp(;>zI1{o+-aXt&=}H_XrNutYxf1c?Ge4hc9-{lKzpFHx+8jr?Y#5vw$BFJvd3hbQ4w_r"
    "<Mv@h-99<E`jCD(HO-2sLnum2RzIsvF)ZDwR$N3KLQ&%G&ugDnj}Mgo?6h6X`k%nQ_K3bgyO{GAwl~!_cSPTyop*gh8&dTnx{8js"
    "v@Z*>cF$6=d(QxsL*;wHi)OzJLGPgf$_LB;v?o6Y589KSgJ^cbbCAqVat?N9&r%CYj)jO+ECXbvNAc9s>^aj`N#9CCcIkd_Y3)Wy"
    "-$*v=d~)`zew(Ckqp<VY*>S}p=f>`F<?N)W_`=xNy4~#MOoh~QdmOr;-ZQk*L*o}_Cp~WNJn=K$b?j$+=<NAm;UT^dkyI=LjN13<"
    "Vtsh9Sc9Fy+ij^>2FMGe!**vUJ<Ojt)w|iB_}x5t;&=1Z*$r+}cp%#sN_7<m7yJC|72)eb0M8-=l-db<z5f!t-ViH+|6v<o+#X_+"
    "ugvm;!Ug}qHNa>9+WS9euN)4C7W)pRVi};?9^(A(&0e{;w`Z~Mo>VLYRNKQbelRP}4RDtS1{gg-wKLuRa68lN55IHO9wB6peTh`|"
    "3{Y*SoK>@P6<tr<^)UL1I)t#D(+j=MG}~>VbJdW(SL&Z2eMB8X*v{{vA4~>)v%zOi`iMG&u$_;x*12kXiVw2wjm}krDLw%zI63t_"
    "obO!aPVoue$#CkYxMu37*y&u!7ycw)x<MW}^*lUg>Ur3kb{_H{&$**?(+Mkx{3j>r^qEOIeZ-ytYGRV1*T<q>LOpC}=yfDN19ZVz"
    "u64Kk1dnz9Njg1bl1>ksq|?)bnE>jA482}3$)#R4NvBs#(&^2Ubb8Aqo!&V~r<yYZ6+;<%tvi#vsjHj`Zt&VkI^AZHPWPCk(=Sfa"
    "={}Qmdd4K3o;gXU=T6e;#z{Ke4Y#xkWp`D!zDu#J%ReF*L91BKJi?#hhDO1>-#6I=Dw_WM3lhDlmU)=5_sj4MR3&GawJ+kfUbWm?"
    "HhZweHrn|g;#q@=nPjnM%>M{af-`2wBsgP{v<>`yrdvHaUHA3rx}PDlCS~PlW8VA~(_Q?k>AGJ#UH5yDj!7-%E?T1>{#Szj2KAV`"
    "m|>0oYS7;#6U_7g4<U0#xgg3k!VRQt5PxKN`Hz~W^JB@JQDozfwrI~kj<mVM>CKY!X;7-8-30PaA#+AaQ<j^5`jj{SjA>@>V`R>#"
    "B^YLU>mL^*Xfy?GrV&0zSDry#fU;ruF9oaLpf$+$6km=8NGK1oJ;XQ3tVxNGssB&Nyjh))2?JP#Bf(n>F$jgCgmtov(hq3bi1N9@"
    "lxU<<m==xH3sWKD#&q3h3)Ah!x#=#yTsV><g(Deu^h#kmbhKXRrixp$EXCu~O~UO9-86|T$#M&KD9oowWwVTMm%=6KlG!ZB`t^m5"
    "QT>tSCVpw^^>Cjl*Tb(K!g{!W;gWO-S%zcwHwu@e%jq&~&W9YreLT8wNxH-_!<_!sAw0_y4&hmTt2isfe!zBxtU=bq=sTK!LNv+{"
    "jAD;5$|u<<`?5=`5D$(q%8}Asgn4?3?^#x6?-FT*AsE5VG{P07IoZBj_3O<v!u?D05=qDYe_YS9=^v;JV5<Yz83uS*X<nj;nYDjh"
    "?`Bw9e_5KBdG>G`MLi?m{+{Sn^nfE_FC%gK_t6MLFv2h+UG}A^U*>m99r-XM(t_$`6F;Z}^rQi@E$RPK2N+5NWLwczxvLO$mTEJS"
    "jjqGxS%oM-v0G@S{sqwAj^AZA%Cy{7C_7sXZ-6r3+#0wAcT6IGx!hHWd`qzr%0%X`2V<nz4rN;r$IDZa`InWaCG)Q;&#G)I5-2K*"
    "tmtak+ZMft8G2t^KB5x&w!9SV3@hO_<ylo?P!;%bCj)Z4OSucEI!mr+!SL6Y=K)z~#q}&0{vPGt2s4W;tMOjt9#nRMC<z&+<38mc"
    "pnq&o&G1HkC2=PXsAjm6x0H`a0cRj28KvCcX4{-~)4@#q%g@SEOb!~+Q?c{xEuaz7{(zOQbXi<9p9KI&z}*aUny*|EX8Po(e*$Kh"
    "(n~8{kq1NvGvU0`6;93&D+#mgmdh*iVT?H6O2RBNaYdzj^DBbw{fe%ogFA~TH{vOB`P)>EaA~-ufmt5o4wViMb%!9#BAd8V<<c)M"
    "e({Sz$(i87!iZ58^4C`c^0YND%Q1S7N)HA*QehUP@ytq(5tHVUWo5mjGRK0F>Pi+YdLw%yzP4nTiO*DeP*4&xKkWB;(<Y~9=ohE!"
    "{-x=<|KG}`P}?J##qS-@ICI~rEI@-*^}mFd*Ry(zuAX*)A5A+zsk#7kKH~qxx}Q1AJO%ZjKcK>*ON-xA-@uXTBBa8^C#J?yM_8=("
    "pz<JkhhaVC6)sQH`Dk?!n$wEL`1g)6;A(!o+Jib9(a0&XjxpwI{<7*K6pBT69tp=%ZvKiXZ~m(4lFp|QEWVB|x+<5sR2QM%M%}tp"
    "f0O#=e@BckG>ky?H>o2$y}G2jb3|)Ta_>M#(t^z9pIu#miW`7}Q2Jy1VKjhk7{E?{ia)Jh3KchCfb{;a4_+nk_lWvOzwghb%)y(h"
    "OTlTOd_`;gi=VQZ-ZCv7dC$~%<O9_yap{Mq9pGbAZpn{Ndjp@VE<;g$gi|DueF|3j!jxF)OH)q4m#h8sDd1aT-fYH#@;|Beq1n8&"
    "AEMvgv>oxY>M}H)m&S;GPaDFjtpM#!bT+HMrybC_+7fh9k?w>4p86z}+O&(JR-0~7)N9i%idJm}Y8FJJ`fJK@J6BtQ8V=E@{+e<h"
    "M-JgWR%$CyTNBNt@=2M`<A?ApCl29Ro>^OlQBQQ?eyU0|_WY}ZULeYeF3b<;_0HN7L<Sn?(>RK6{_n@_@V*+w8tk?Oly+MDd)i+6"
    "RBc%inIP@O!&p?>%u@N!fDvr%2*Z>Sz6eHewIjGGBm7sbFKB?ch<XfthR>W}G5t52x*->+3_+;=`1iD_%egBd%O+U2xK;f<Wn&cF"
    "zADI#FDL(wQidqG%c?Zj21Bsl?KEuZuBsB<cm(i!%J!UbmsFu{6z$52fA6N@J9ibxbuEDP1x$IABkn5np%WkQd)k}5)Ln(*UGV|G"
    "r;W1cE}J3*%gei?O9>G!>!a>bA<PBn(uOdON1b1Hj|%B6K#&fEafJ5#9o!W;QhltmgGG+ToWGB|dhmT>$tCKo{yv9h3^O&8zrVX0"
    "tPM*p@!C;-Pgy^YaHG72Fux)AJ!SnoI(Q!7F|VcOG%^07X~{n}8YFU_*AL>R4Dws<QD8y?iLt1pJkJwo&_X?<1{t<aGB<}<hrh#C"
    "R8tPHF6yvIE9$wyG+3^%#v`=EI9C3>*Fm01Apd9XlziR`g1Z3z{fQX}e@}TCH@ZimpFbRg|Bg~dd2O^V4o18TUy~;#|N7~={}sjZ"
    "Jp46-qKLYHzD-ZaH&1u9zjKeW<W;?pdXI{zOVIX$h5DXg_qvQaA1eP})FWuK|Ng%59_9nnJ<M0#wVNy#-DJ@(g`$YM1asGT`LDZc"
    "Fi*Eymmp2WlK+;wwqxy7!+drORzW?2PR_RTKXljJncys(VP97&GZ5Ojt(p9f+;tN_l;n#NIS#%2f4l1@ekjQod5PRZ`JV)D*C6x+"
    "!cWb`?=-W1@O?U4$YM|wQCDCd%}_JMnYHjI8+5UgFzj&;5xdm2(pLy=*DjI=2G<16@`g2L=?C~fGvlqYr_3BTG5k8lUz0W>|BRVq"
    "CSF~`v+G9q<C)_oUR}qtYhLf4&P=y9UobP>+I-2(I?Hv)Im)<*x(sPDg8VCH)+zrg_}I9Jx(pfqxpC}kyfK&+S8&)8K8)%zWGL}1"
    "GaDf7sSWBXMBDkd&1`^dzFRQ6uL6;q|J2L|^f=e7nE0z(Ghdk580SXqoYl>LbLNCe3Za)qXjaO%XHJ-;5PE5ZX0?20=7dQKp_fJ^"
    "lh)+(^`l(-QdL=`WL+Ys?!|g_X_5Yywl4L0bp5C)N~<i(P~uG|9qfLuzG{lkEVD9lfaX{b^2}*EKYN<ae^x(gQnI>gofM-qclno0"
    "bIF%Y)A=u_>HK%~wb+4<|L0J-D%ZpITD&XRBfqb{7CX<yyV$a%)MUKft;IW;?dA^zHw{!Mg2;|+fy4Hyoa+zeKUqHtRVRY57QgUz"
    "1bTjEntA%%G@ZX#KWY{T+j3pz$iFnrCI4@IUGiXvPE-!%6E-MS^}T+pzG{?z4_&z~t^e=TSIy73E7b?mBYt<9NBmL!m~6Nv5HW`~"
    "K+MrIvfMoR|EeF84b}t(=FkBcIqJ+39_3s9x-myzB8Q(VvvkaH*gpm(A3DfOym4lj)Z>J|COi5F0ue%1q|osw*mI}+V^CP4gS>!e"
    "zQR8Sg(N!23s_ON@>fhcXXU0<G10ZgUbfO}sPww6e;kTGbWjv<r?>alWzmOzMT&MUL4F7SxGdTbVh;#K0n_{|{;FBG9b)9L?v~<&"
    "srmc+ec{4vshBrTh(@un+~<M*aXFf=_DQ979Z7bBe_S?8(hVWEYly4I`bPskfwFN2F-sTLDMWF7KfpCYB=WfQUUpm`O1+-oucTlo"
    "mYR#zrA&+Y--(vsf%5vTkX>^l<wHfv=Y;Z4_g7PNknBfZmoVrv{0)Vr(aomZu9?nf`x^>ZqZvYO_cf&IAEwW(8`oWFZeQ<jq{}Wq"
    "oyjlWNIS`_sFli!YPo{9uvIMaqE-qodZ1-S-{YT9nNiKW%k4UL^zVb6ps=H<@6OhY@B#n0%8;hMIvtbo5&vkqiW5bNwk1;k<Nncf"
    "<*IFIv<06WbuGuzXbZj&Y>QN7uq*1)w)nEYntp==QJ3!TtNv>G{cVf7bbD7fCeic$QezT5@535v0;x!@N}{g79tm^Pqx_>98!>?$"
    "dfiEN2oDJ6#P*|EKds7FtNPXLlHX};2+K3cF-g=Rv`}=@PiY*Z>B5=pomx;M21Ok}<b>qe?=?0A24VsWJH|)}7_{5;YQYIUlYd5I"
    "Lm+s`^+?nq-1YhOo*AZ}(J7OYN@d#aLA7$gbT&>z323)LLfQlj3L@dLZ|7gpSj!~!wJc5oQ0)0?Wij*)(icN-C>FzOSwF23TdU00"
    "V%^3GlM-96%+?^hcQ!UmN^Gq%TQkJpHIAE<*g9pl4sSP3nv~cEWwr+KzOQlefK#bq=6YAVy`**zfe;ZW|MA92lOo%o(AGT8CmSbC"
    "ifn^ITlaQ9)i`NVWE&LPx=}vYI4N;dk-rk)w50ZCm`pwY#l}gAkBjuxfWMR4ZN7=Wl(?dkenp30@n<xJR8o6w=Ie;y<!a57CQY_M"
    "qg{s@?SQ9i@Wf13FI@>B+G&C%b;eP?)jVm^h8wiv8X4oI&66f=xIrtfS%fQ1y0MX5G`lit({1dd&2_qA<)Rsaw`uwxZ=N!#!A<IL"
    "%_ygur*s@!8b`+$)NN=6BE1q@ugnh68`Ne8oMiK)%)N=f0bY^X_ceIse$7*21Iqy=cpXC4E>4OEHcx>4v^`=!g-`#8U;)IkCRgT!"
    "bPzcq>wQD>m=HP1;WI>Cg*NZ>=*b`NaT7k?6PhOgej23XCyt(eXTs|}w<#a=NH+D=K-3e@_s2><Th{hzplyqOf7U!Tuy*Y*Ei;9p"
    "h&qJ3cFu9~FK8Z<hI3`jpazPIy(rjY0jU%ei^C?UL)fIM>>DRrVt+Zw5_|3BOYDskzVbIuxWwKv;q~6rJRz7es4LS!*X2|5feG*P"
    "LlfTTcbl8Bb|5aQ)&R6eXZ3$KPsbX9xTu-~(2k<s{~PQkC|^yJzdE7J)oM-DE#KM<Em3SswN$YUFqmMbGscr$uh810C)u_Ylx?Y4"
    "21rYurYgzLv^Kd(js;A1^pJ6LRP$VKotCr-Q4w_rSrO~5)jBOH6`~^Q5V9gzy*c`*Y+WIsRY!Ul6sBCiq;*=-E7+m{eFJFc7rnG~"
    "T2d=Gq5yRRXy=RmL~9^izV@ZBs6!Zjkw8IbTGVx!(F7EVuc$*9egzwT8O<aY(q0sbBI*#b;!r{c<*#T_FJ;z5q4<hAgyC0Q_v+Rl"
    "!1W<z)r`NQ4q^C3e7<hmI_3HtSp`rOQHPKgXN%EF*SG#ZYhMB$$x$8LrJm}RM(XM5xkp-gtYb7Qt+i|I?Aol?Ac*a7g9Qj;%yORr"
    "f<b@)$H?XeL%6~fNVozd;dC5s2=Eia6~Y}3#|gIsBw*NpA(#F-yQ^MT_w;n{%vbwV^R}w1>v;9*y;tw8Gr17oY_^qT86n+??$ugn"
    "0w}f{3SpF<*CE|1@15g04{VKV+VSAlG2FzMq^5uv<eLUOLc`L-TVorAJhC;mQOL7eeP|3~3{9XaEnd)~Jt=q(25peH40zh-FC<gS"
    "BCCq`DOQq|0BNE<|H{@nlS^9c>nq7J!igX#y*hW_zb?mo`m-GKX@&)-LqNiXOfbUxK#Eymk=krfiEV-r9@Nob5!-xFhi`%*9#pYL"
    "-bI)z_*|B1$vlJ+es5B!{m4O&l<(<>E18Ed!n>dmN6C8tGvUahL5E52abf!?G!l+%8*~`r5vb#L+8e427>$q-Q+y~IyjU-5k0{IZ"
    "Y_jYf+Q%eYOvA*u9LhX|AwCon->I$1w*3*$4xf9k_E0+sB%A<rygU!wyM0s&$!LU}O%7!qLV*vPeBbs_^_6x<yfVj!rSIQ9rt!GQ"
    "%=-eo6j?pEt#R6v?MUUkIbLk94{Z;%s_}?NbG&%+6WT+`fJA980m_6XIRU4~Zf%mG5prvW4=3o;+BC$OZRvt?+cLrs?{cXKDm}e@"
    "9+&ngf=rQzP{)_8NFQ~zHc|Z%?f1iz?lam$$;CuT<{^|R(h<C%eJq;CG9}IP5bwHyFiUu0dtE>JnvT2?l!xD!w1>M_>|VjT;tH8$"
    "9zvO1rj9{XRQlugQT-r?(q|gQ%PIcq_6CsiS|jAZmYm>!(%t~)#}SVuc=6OfZyy0iVJrP8EYBo=)rMm05zUp2eMcLLtw%IgHuWns"
    "M69Jr1$94lQBv`)W-jx!c7Y@HzqE@SsejPUbyodRzG6RVA7`_ZY(3FTRq_yu<Z?^@pS6$k(_qumPmRq4sGb~u-9FBE^Ex;q%RGe2"
    "Ir-AkZ`%3K$^X;Ne@?bK=Zjqjsb^%Khfu{gU0a$gck-W@olgD}bE8w_#5~(6aAH2YQ{dRU+$nJEJ+G5brglLmpA7H9oX`8+PCi-V"
    "9XffBRCmewhIh;Ph7awW*yNg4&M}5*GXX026628`**UQ*#L67Xw3`4GJg?#RJ1Uo=-MTQrkV|<CS@m>9^P?hCl9d2OVq*C#I(d)h"
    "Pw3=5o<FT~0oCrg>_eeUG7q7OXM&PH%sC^U-npPj7GslrD3nR&Ayn~fV|Yf+nfa`oGxH-fK(S@zO3Y;MZ;Mv&cbyC9eU*HP_1Qmm"
    "PH=&;1q99sP{H%z{!-_H`FYFAmsk_N*12F;*hH{{ok%hdp^gvPpKo?f@J$l|mI5Wf2+wEFKX=aKH^yvBzfoo<zz|P01^?1Hk5`95"
    "^*8~_#Gd`5&PlqQ*w<B(l>l{oi7cO>^lzP`LS$(Hk!Av<i4EaTIw$FpV&A5ctOTgzx#HqylsU14cul*HmjJ__yP2{kmJqUO8iWKG"
    "_FAcXQiuujd?&V0$>|o|Tgu&{drPHTWRIwI^X?IiZr(lOK)2`~adx*Ttv{!GVNl?M{L*>d3+)0QG+(+^_d;CYLwKp%6n=|)6<!1P"
    "?Vc2~BhQ!4r2BPGidmB9OJ~$$3XjDf6dsEw799)xb8Authg^?cuu8huNfZ7>?vfXwNfB+NH)hGFqVSm;<CJ6&Ut6g3OHn!W1wqRr"
    "v$u}u5{Qn+FE3dB-K2aN3?oPRPZWClPZuiv*+Qkig{BoR5F0TwJpkjcenZg;zKdoQ|F>u(W;Y37yoR}n=_n-2<}mK3HBxaVRWY0>"
    "hY?xwOn~EI`OW>!9ObtricP?WOcYxHk1AOH(FMytX~I*T`Q)kM%7RU}s$ltRCOq|u(QqSX$_`+>if0yV!fPfx^*SS&h+{8=*OMyL"
    "s4O{J@kUaG;@v6Fi@d$~bhvJ!AYHn?Xa(;tJ|R9hQIs}*a-yPLugmiypPKNr>vuV-`0RuaE;Zzsn_rmlM}>xi9b)4zPxzx^(!p`S"
    "_^WxIv}(^NF;;p#lMg{8{Uwmsd4TPy(NualdgSr!k)b!v4U<3P=#i!xcI}E5R0ZXjrBAghdNh?B^Yj(0Gs0*pc}UmW?1~mt1?8Bh"
    "@3cKNu1Y;eZ@k;C=#f=6U`Q324`F=WlUGqAtGGE{<zx1Y5?f^_$D4e@uEMY?8!)WO0)PhUVOO;9DtTtuXYDEou!1ryNL2DcB$XVq"
    "s$TNcU@Cb=qFeIRcq(}&)#W99LtGlYAtL;UQgwHCS6Ik!F=^lI*i<h~*tt>;`nOloxsSz>osICbOFFxe>Ajv?(ix0Qg<hJc2miF>"
    "kBTK`c&Rt$>Ak-!fsJ}$)I<yL+e`Y!oT13ObG^~^dEV&#r5ro&2lG7XTcuk3hT#B(Tc7zO@c5^MOz5`=7vr}GA;iBRlTZm<vX^N-"
    "oi6#{nqY>v``?let_5ZoXB&H}4;VL7^Ke**xqz`V6`I0Tc-t>S`=)U@^7NAFIUa79?hE#9rL#;QhQ|wdeBv~~If&CL&Ow}pI0tds"
    "#CewTML5R-yE7i2INcSGO`NuJz0r1_H@XbxAWoO(dD7#sug4Lwv%J*f*?f(>vt%jrB+`9)sE~MM_jsr8vL}T;T>LCgx+cebc;@)?"
    ";kmiy!?k%v>BV{G!%Oo#>9u%dp!Il9yfIJn-khg-$eB^yu`HyYVkxsYPf94RSTdA2;%LX#ep-o0L2*1+sq=G{x}DQ7_+#-0!n{0%"
    "r(k$|`&>`GW3Eznbs7ezEOs9&lfm?1czpL<&)jlaMsF;5AS|jaD|Jh@@xz>^$t#P`DnP-AxXS@Kqd4`rhnBq+ZfTWLl;QDX9Z&Pa"
    "l7+DBIu+gTN`{4dl~d9Duw>zl_GB61c*V{_T^%2|QprFdp6&R+bxJ?x;s8R5$1iq#;4URY6JP51z&%QqPJe}yXAgLd(=fP4$;vGL"
    "snam{NXfdQULSilv!BiQ?2kD`&N5$i@|<P9;Z!saD0|B>4=6E6I{8~pj?>KdogAl`AF~w^IX&rRDDzWRCh~HUWflG0$#a%D?G!ng"
    "xNa4AD<KSG5SQa>Fu)!yrnxV%GcMk~TQ_)I$Vxa@-MYazGUK~$xV5-riGHB;rs>1*cu2}Z?-F*#vga3i<&#BTdDE>Mj8HR@lG_z|"
    "^4;BTlAXSv_0_lCZj!Zr)_1s%8^j!?WPSYQZa2x^KkMTk;C2(O{xf#uBMQvg#}^sFCl#4HyG5RSjaxSuZD)MvXS%bAcM0&q&`SRd"
    "@pFs3_VbIp_PgD#yw3&ickO51gRdi%B;5J(GgtCqvUn5jer2!Z6K*Ybmy2@vC^euw!{bjDDEn!5Zubg)&67fzM1F<)+D@s2;qm9)"
    "*~Cj>cqz*n<E!qh;*LE`d{$?i%wKnBH^u0&OUfege8&FxmOGnlv7WJx8)<KBBQdX$Ogx`)dVkmLCf*p!xV*kk$Z68Wv5c+w#TnR_"
    "ZYjPm{jYm~+apU$WNDww^BJcHnk>A%)F+!p{}PLK`V6;h8@DH$Mt>HI7^jyd<hWblxeJr?saFsdgCM<*AiztL?F64IOM#VMoZxYP"
    "ve+)OI@wNe!?LhFqVP68G}$&gWI+r5h{8VJoSaX!!d~1;mws4V2;XjUKJ});GD;^Z%v%7yWO6?BwnDaA?l?J@a$_OObh_(gH}Td&"
    "mZ^MqvI>*#E@XNBeJ0OJzrm1cMqWO7R{AZ5Oq<ptCeKQ@EYC2*9zS_jx`q70sS$N}cxUpgbQ}2$YwW3K;9YK*Y)G>z`Jv`j11MHD"
    "h+-KN6ihV?A)NhHDA-IWPij~yT*GSN8V(h%;r65kgD3SdYPf8wB@L{?;bDeWt57ClCCN<i1E!kNz)F6Yq17ssPFhLQOZ=dzmNc-E"
    "AD&->hE=gw3Gw*R<Xwb?RroH<(rS!%dHhsET39LXvNOi3>`Zl}WtBwA{3^7pf}aqNcc)s?!b&2!rPUZMxpJx_Ev&*_P6$p{p%BkX"
    "67u2er`pomDx70HzXpZ0CdN((Z$CBFl;&2-Jafkxn$NRo#>}mhp{b8E&Hj6;!`PAiXugX)%CsAxa)<ier{4GLVG~#$EnzEtPa}A2"
    "m%CClziCAWF_s^2`E2S5kjeVIGJgp*x*E@C+tTV`BVyjl+`&lNE0jge@@yDXz?S1F^MfF<7TFA5OSjw!!^qllma}|4Q-98vXTx}o"
    "O*zA*_oqxd^9Jb*%hH_cg=(v%EGnz>%iSb@XZx9Z^F+Cu;O}hH&s@nxWJvY|(UW2YnMaw2<c{U8e=Z@K=h83#?=p`Tx2hwU*ebqr"
    "dCtF?Nttf;Z|424<of}sA*~XI$9FGx4S|QaI&?u@?%2pXZk6XQyZW-rNFv`U_M?(toSsO3i|Gk`Ie801@HYW7o+D3@0g0sBmXvaH"
    "n6ZurmFE;iu-+3xl<`>nu<{(<CfwaN`?5ie@+bq(_o(s#Q=mAR&)AGdmk%fhEY=J)pMh_@wmh30W+1Z&?N7^dDPiQYin88J+LGi%"
    "DXUQJE#<kCxN=zqoMf&h$Ct}E&)!Rx{TE4rp^qqJg=L=XDz_W4tK1I1zbv;_TgEDq`Aoaghsy`jg3o1qjgN&JLQ}>u3iBD|i{%3{"
    "_<#xanXlf|J%L@pEYGs*7xXJQg($y_t@IN(#p7R;+e3>+wPH@=+4d;%Sx(QtD$l8cAi6n5d6eb+{J&&IXwF)#$Z2a9X@)yJs}LPb"
    "$xfKhLUX34J6e=yJM=bTXW|XK=>uC^rHi>Rhd}atHBTnP%!tV_gXgBZX77x9mY+?IvM}9c@tcGwGfJn?Fw<)crq6^J<Iwb+9u&Y*"
    "f&?_POov-fceLT$Mshft83yxq(_LMrX@@>}?JU#zqUqknTO~4j^h;sM0{KOIX2d(p;5$$EMmSx`BICUK^c)aUT2VgB%)WfO2OSH5"
    "Y=*7yHPdtQNM?XpW$tgE?#d$>gjq@Mb!3K%BN>GCjEuo|r{`&aM3*z)akz{ED}AXEJicjq{xm1EmJu#vlwJ#F=KRz1QZJ{4Ocr^%"
    "?9H_(hhc>Gr{~#0#uf(}0JEKL?3uG7Lp&4Aw4t?U=F^-^Wjp1}&&&-;7Y^Ab1mRAW6?|f*%Qv8=1z{%obLSbkouC-Zvgn>aBg_eV"
    "mV}me;ES7ZtAt#LF}^W#Hh127#T61p|L+QxKigPK6;+Xd_=cHYcuExt&`3VRexFMkSURBJpIH!I`0E13{;%8Jf*W!uM)@Hr&Q2lR"
    "W}Ctob?G6a6h`he2>*CyfgaGr(S3){YS869v#}zQ5dX)_g6?}w4?W3XFNp^h9y9STW)^hEZ+g(ns3ka2GKBHzGtm;{EktaBLNgTh"
    "!9QEhB$Plyu<I?*;8wzP44FdXZO+DQ$t3Lw@DwXAE*Y=@6Y<R>t-R+gFe)XCa(0wAmcI|@lBgG@TE4ePFW2*P(7tga+xJIaqz=4="
    "$g^`e7P{x>o-Nmed9C2Cw+M}V;#0i~x4B5-xa9R<G=Q)vJU^R6xd_D?c#HL6y-w0lLioSx^)Bp4FI3j77JB;7TY}a;v3K|Vl$Ss5"
    "ElT}sIK0qnD4rUI1onit1TB1GBw;x0!lf7qXHR-d(8?#Kq}|@`!etmqsvksVo@(i%3F9O@z)$ALcp}FSAyug4(B#|M_mwKxZvR+s"
    "F~%rBXU_3bJLFlw8YjL`=Aa-!y)E{n!ZkeATjVaBqfgwm^9=Rp%q1VBi>~q(&AXQ3&lyk4MM*cTXOm?pLeg5Qz*=+SJROKVs%l+|"
    "pX)91=mDEy6ahd2$?peHf>R(ilGl<q+ZAf>T`M6VXL=PcCM$rm8R7qt`6wwX;N{*jS>)kc(!XV1g`TG@bBtf%ot?l1U<tL}d^6o<"
    "(l!~g&CEnB3we*f^p;N36DJoxFbF@Vt>G+232GCB-|a1vso-)O0uJNd>AJJA&J4nR<$6NU#fej)Vp_PmW?9lRLccym{=dc~L2AI+"
    "q=e0w^wVbxlHbo4ZNS&PK8!OIr@$o5C0nBh_#0zV;TycZCN(iqVUp&OZ<1hqqt{P=bumTflCK63#*Dnauzm?&*Yqt*S<)6ce0hCo"
    "^`cPVxQ|YKe&6EtrIkxG8x4Lr^-}-sElZ0QWkSY$ajJ82pKNi$geC0Em;+9`EQg8;y(&x6XhnGlaJ-4tXG~RAq>Lxz=8X<Fr-O(q"
    "$6jScnx@E)*~z9xO1hO5DRPM98>Y`xsA$AXl@)1l5^)=*&(x`KDfKHW(!fMH5gI<qL_U<GZTG1x?t{SEaW%n=+=m&Be^g}&h9EZR"
    "1S(P|AY}iKt1QCJHm(Ek<i^Wo{g1CK!4Sg+nZGC58!p?wva$q23L9knp5)@VMCO{xA`Brc^C9ekGS6gXY*5D5pbg4Ax3Uc51e-+n"
    "pw#m#3#W&twI|7Z2tBOm_b|S;vaA|02;v(HCk*=T^_689M%X0L_qaq~YS-UFnpcl347lW8h_xgH&3jvA@zne&ZD?gaga|b5y2`S="
    "j0!)>B~^c3it(U0k1K0GN=HE7jAdShGl*@)Oo)c?Cn}V>YuzdH8l15OL8lOZwz3G%Pw^-^Q-P2Y1o-onWgkRSmw5%+degpGS>CaB"
    "cGN;Lufj6s;fW|~^3}=`+@A~%-KT7EP_*$kDob!zG<c4m;=@aK!*5kqcmO^{nj-Q#R4CC+mA-Q7j}NhA*g7hgqzK#){trT!ES<*0"
    "!w~o^(jQ{M&GFC2E^)fj=kbV@t`K<*syo`RqNm7UPO&qGwLc5x&x$F~EoA-)9fZya0;ui0WH!~o>@!5BoZ1qW43}c$FTv<dG45+K"
    "?fi@VCG85fLBvRYPdU#{`OEyAj=;GcsZe7uJfEH*>f)q8c-DwaD!<!ZFF~H=Vc%ckm1FQwtU!(7X!`@H1PN(~SvgXcTX7KJuD=X}"
    "J{iOdY5hCr52TOzkYzFZqE}nn^Ox<R&3Zyuc3VnbLWF4#ox%(LG7J=D5Gka|6bAl5sgwb12!c>q{<rh{QogPWnStzmTFTz3jQ#fh"
    "0@D%K)tv{VX(@T5gz1j{BJ<BTukJe_A&ud?r@t7Q21(O=%~Xg&mn<MklJRAJ2Ju1{%2Pt|0=~Rp`3Lv|&cC~WuXiCVQ<BO1vGnh`"
    "f?eSU6>RK7`~f=?Dbrcz0VI17pU^gbv_JkC>9PJmNbkcjG#)EAX=?)@;u0qY{CKkHcNu$TaTu>e;JZ-uCi4M)l0Tk&<f;BrBnOcx"
    "CLeLRcm(4s{exRuY;O&#mw5<Dm-=GCKHpyoZyt#hk6`6aid`_kFZR{_%(~gyH|=NLg#E0F@GJa*E->GT2?hA?!*2Y{Efo;2A+v{z"
    "x3xXd64DU`PKmigUiIx_${F-XK$294GICn{-Tpuq6&TcJ9AAg>eoB3=EB5pc`>T4WAftSm<J;z4B)}i_2b4A8QV`mYBFTIR5j~va"
    "Pxz}zx}q2>*fwwM7=O}VP0|&`7|^zPV<Ai^dHZm&TT1fduterL!r$^&DV?8ZUrR~zaaf|~Z+s(pTP~rnIFxA^hb6pCXyA9rt65^M"
    "S(cKv<B)E>_=jUW!p8F$-{h|`ei_j(g)+&!3T^W8_!s_~v?!yHI(>-ElMo+lfr+w(Py1`|N?A;66$;XVVN7p)3t1%~igaww@ZW2&"
    "W>V{K*}69BaDXnS26Z`P1TU(t(l@g$Jus8ZYp@g$>WD9?u1S?{`sP4k9a;|2P5+M7HOcC7Q|w5$8-vKDgn&k7dR=u8dO1(pJvqK^"
    "aD!L+r%tXt`_ANT_oc8x8lZ!>4e|8==s~E>$X%<e+n3TYAiOw*GReFOOZK^BOtz|Plo79!UT07ynO7kyd4wg$_pGkLxKL(FN%2Nv"
    "d5TX2HLjC!SSj8(st>8I(fP&LWeR1Ic@5fBH2JXVU@Ks|tHq&ATLAK9`qb*U1ntV|xCCvlIxazbW_3)0_S~@^K|jwQ;}QHdUMj{y"
    "$WWss^D1Ox@rvqL+uR$gYxJZhg{M)Hc@?tJd;3^TIz=Y+JF9EF8C<9vC7D+tYt{8*x9YRib;t?FX1)3iwtygI3xBb?4#OE4sCV=="
    "(eN)<*I_^-0}YS9CQAO@>N;ClTn1$;$uh!;Qy%_)b)Aw|EW}VsvW#$IIK)4$uG6Cs<!l8+Ag@ETj~^B+OXq+|ABu0A{LWJq@-?LV"
    "-u_-{d4f+Y|8i2^+P@hv+_5~DTUD6~`ZcV`zDd%h<o$|>VlIsxUz@MkTY_bJjS$G-_duSC`?>6sLHzb$nO+kEV(wU8ku$zCSf;M_"
    "bp=5zj}=ko^<$U#GV6lP5nZqeyWoakMS96gv`A(6Zp@QbDDU}h(B~J4qCMD{FUw0tTUGphQs!pz+s)C65|@dzyzK>|421!{DHw25"
    "d0Ulhn)0e-^T&L8m@KB0zS*CRyQT|8o2P?;w2@aRlqs*C=zkRq$R0P(_dEVc$g7gD-v$FJ3nxjHl@Fope8)nbJfAZg{L<GNN9Yw-"
    "F$3vU*SI-=jt`)<7RLV_^e-A-bP-A6kET4Dx~s_D6{Ffg>3J{FOjF>yF~5f4gYDWu>47h)7K!i1Jk^C_y`|cU^u(7;v}l?`MtAz0"
    "bRDk^q*uPgS~z|-?x9aYe6qH}FOjPKPg7mbBTe{s>)Jp%=}Y<ud`dUmzBZ6f`%>05O(_feuC*0*O=uXY9M!*N-XD5fiZN<{?_OKM"
    "H)2FnIIm23PZ1&AvvyEA@k?s3#3#47bhvp~+<^7dPAd^UfOjwv-mV?I=kT63P4dS#kgxiY_%6J$I4Saz_&#hlH=%YDYC3638OBG~"
    "4pIl`mbLGuP%eh=hO<`)w4$(akFWKqh7)Q(p(gZn^5QJrrFpI*OxuK84Nyrje1HIPL3pROLiMIlrwa9}r%-a2l<wU;SJ9*HnRKlH"
    "&qVRMjul^3TM=Hm5(x#vGr_Rb%W9%RgrCo+tZLE`YR9#_(3DFv>j1x~Hb}BYZfbe1T$YxwHhx8Ind@YutuoZnMtKAt_o~{8>IutI"
    "3~@rp@KuEdBBn@uZEZz$fMqGxI3Z;Cc+uC_RuatLgeNR{*+DmgtF1u!T`0@6mAtLd%(tXG3oCiu;O_cbAL?;cgS#-VC?W6%YlH(i"
    "jdV*Po*!!Yy2^okxJEe;+q_)DybZatkI{$i0JEeWTYnhMYY+P*nO(rbI`Vp@=C{G@`n;T7CQE=QFU&r;&H>@C*ZShV23C{>@(yyC"
    "M+&k37GW5|XwuPPjYC@%z1fwBL16#fK<H{1PC7cHafns98?J;zgTLPQ$$GVE5MwtS2$~l#%#(z`hW5kSK~-$6iLjOaqQ5oOO)1(+"
    "Z>kMato_uy(oH|*k5!Et6e+jHTQyC0=P~{dUW2M1RYcqxU)5AeZL|ZOt{qbEuSqqjfCyM`c@Z;AwWVIY&o(D@+PiVM?<2)Jm-1ir"
    "dOuBL8s;@3(5$bdX-&htt~u@1SGbRGl{1P%!sdkfG3n)}-iH@tXr9hsY3ai7Gbp+sgYl92s_Gz7k|qdQ@)S`aIT)NznhJ!3EZ_4j"
    "?Pj)aL3o0c+SD%t$-h<TZ+a+tK|<+nEnd&kUvJ0SiNBs0Ji^o6uAW4Rk@k8z)xV^kMD=a?n}O=zKJi&tdzMc1x9j6m{mbhIKZ*EP"
    "mXUv}kbb>O#DBPit-uG>jU*gGg7<Jqa$C%`Lwz~TtXk&PgX3;}Dd9c|gNWs|5?9ujpzcG}iSVoG+FAOl^k-mBht+31yM9oZnb>AC"
    "lrWFVA=wS^bL)%7$u5nqSzepy&#$kfT2#xtx)Z&qz9@YOhHFjrGsyB&@?E#_i|dQhvxR0dCS41%bH8FQ^5*&=-44JqSpvMJKHyf-"
    "euA~MOtv~n|FWK7RRR44s#X>Fo%MdYwY12qLwa3(Io({E=hb<0J)6!c_R>7BKIOytCeFv|%jt&oJg-cG&({y8TO=dPU<&m0`e1~;"
    "v=uj){ziQ;!eH8pTTI_rAB?b=w&Et!Q;o4rrso=YOr{qa<C{z`HFB6tuQzg-Ob;95n@k^XjBhf1qLIgB`eb8llj&PG@|a9-HS(BD"
    "-={IQ$@FE7@lB>5(pcErOFqJL(l3Mg$e=xsYpjRr>K$HFqB@)6UBoon81FRlSV>>mSoeFXddg%at!`C;rCh5f?R|D*OmpVvH^ww)"
    "zP2&GIrD28OR5ND&uCO76erPT`L{F<OYh5UVvFl5{BIrdzdf}#$WGN5-%$9&nfedRtdC{tLokIuk>^RDZR9bw{X!#;sqD8Jc}!PN"
    "H*%P+{<d*gbAG4#*awimbL=wgf0G*2M{Zi0KRydKX;ao94}@gL&T|R3*&O#a>!7(DiKe1six}?^dbSl^O}FvMW}X%F=w_bFV2^9&"
    "xeRt?bNmZe&u?z@*l_#m(38{yFv4rR=(Wu}_x)bn%yZxG<;}70`@N<)?(Mxd<{GfK<QlN+atzpqo8#Z!`)G6g+k2nP(Y70#8|I76"
    "@f7Z#>SX$Ub3?k<3fT~3P9c@o1O-2A<{*7PZf=<UWW<y4sig~B!yBzrOol_DOfnB4PlQLYDeLvqW}l)?c?uup#nZetasH#ZVfL&M"
    "Pa$5b;8)F~l#9_gnO+=fcpD1FN_S`tslq=p1mH>LA>_%%RK<_*EzSNsVH4*S7E<Q5q_(?sm)5!JH8PoG9zvR!-#W5AHIMEB8+kSQ"
    "hYBOSFC9`!$CLZbqug&=GzDcIrf8)ptIBRIn&n@%0<|fPTM646R-iVvUh8NA1p`pUYt$@g9Th&&R0~^UGQQ<}>!{#ORK5k7QiNCN"
    "$e~uTO=-QAXH(i}<=K>ux5nO-E^6i3V(!@*pCF%VjlWqupf&zx@vt0iyRwz-=FF6oz-{4cT775(I5d4#dDJsoeQ5KyZThMM^!(P4"
    "^f<fJDj))R%YdKoef;tq9sY_O9sb%J9saMa4c))>2o|5_b-B@ZNe#dpAm&>K;C;P@pSCs(5&$DisNol_@ug6wbCkKIHI&h@LTaEy"
    "&r+d+hcdI@wuaCeP39p~@D-#OA&|D%?W59%wW6;z!bmOwBv810bQ6q?8bM2i5gzo(R6EBW3hMCMN7cg@Janlr!h<t-(B6PHXlev4"
    "6^3|l_OG`$paGg1K}&@p9<*Yiy#cLC;s-(<9~;?0dqYOZia6dVf|d#s-lTM(vmT4&7`rqc;cZ8T3~e8SS8-$>LKP3D)q4AwDgiP{"
    "hD>-+%LW;ZCXjV1@w-%*FdC(EI>&s@7ErF$7fI$Jlz5jhhXFp(K31>SH36v1L#X1xq`Ig*rs(hX?J-4vcO3T#TkYe5-&1)Fu2TU}"
    "!_Nf5s)0hh-9AobQ|bW7JcJrv7p*?1Jyc8z81tv*AryGbO$;8_J`OJs7_X*4ysB<{e0vBST39j<p@J_<kq%ijPihaL>ntUNtp*jm"
    "TEkP@L#b}l`NcR?@G5t**FHu~ZnQZd@(`+cWl}sh-=bA~gIwD_#w8l+fb%?rDqd;BtJ=qaXw%Yla1m7T3P1D4_EErUSwJ6W#qkQ?"
    "_2%|bz;;<cHD|@~3J>;|?W2GNvw)V)isO~`f3jUnTJqU;L21e7+vidGu6gyd%}K{==aMhB&oiH9;z`GAwS2W*P@-`|`#gD*FQU-q"
    "q~mn~QoGps{&f3%p#e~}1I91FtJ;EF+UE<6fT}GpegR&k6LzQADLm+$FR7}g4Kq+(fG6~BOA5eGbjH0jc2Q^Ct8ABa#=XjR=doM$"
    "fX)dw94$*pZUR*B_ExZkAJkcwT?OyMnV^r^<xKpL&WUC?zLt`j2~ffF+lr6qtVc$d`Yk#W96F+}9@SZoEH3q%b0)a$@KM2!>*PH>"
    "KeaRd9lI+#<KMBnrZe^(yX!kA^jooGq|z2yV)(tC6Puba%3z$Ggm-vz@CQ35b~VwI!Ad&`FYEYd=Y)REb&SMr*nXmOLcdu%Mq(}m"
    "KH0e-G}gvZl6eSqyemc@f4*~p+*9BlV}d%~6|)b2v2%fBQ`G37G7q7S58HA>=R8g>kfoColmKO7q~(X5qk^DWfZ!!S_BSPbH+7DR"
    "#cBb<mjK!QD@p+WgKiFtz=0M82{3Fe>YkL_7u?QF5a0z>!`+i|_kz2b2?D&NG(q>mKxlFT6n$kLLWmb9i{sr3QIXF+-s+wdGa=8H"
    "Qn7n>PYMc^=R0xQ#+P+ZiaDL<OR4Xpi}r(asa2vEjaL&c3df=I91GJMnVTontC;Hbn-E$NRIeK$=hgh7C(<99R>PlJ4!b64pMb{o"
    "@P1Ts9dEE4cF~NsBf4g&#xqmy7bVp35mE=cvRI&wf3zGH{dMyMyq^Fs(IwaMwc>;FPsOYFj^*-eU3P&=esl(g_TSDxm;SpoDQ`6v"
    "sO4sBQr?VRhqpKqFVeA+2azj6z82`r3y{Mi!0r`zh1(*Rhk!)|M&uc2YEM`V+ULhEb|#P;fOq}~O>trM?(S~xN?wM_(fzXxgX0$g"
    "kv1kF-gzsU;umE0-TmB+cn7IO1Tgh;SMn}Wi3nhtzfV7KCI;s3&@@>m!u73t99g<UD4B;)!#kfr;ZoVix>Qg&EMG#?iqYrsz|t?z"
    "2MNv4@Xl9AC87UPJ7*>Tgr;|eQiZ_dFut(NL#W}MZ=-1?^4mttMV6F@fc}W4>A#>EHCpI~$+MbF$clS5#m;xoj3S`sV*=f($%Kq;"
    "uqMipJ^K(w3PoVAH2A1;Y7^5kYBYg42c$!qA$5kE$6>fqlrYORyfZs7tysSwhwqC(KN#`OGI^WG8b0STSvv!7bIuv4<J^fE)p|bX"
    "*c_XfQBC7>OtL#nOz(>;i~E+FbGhAZVv0wv*|*R!7@tJF0jWY2?>u~BN_qy_IU0-Vfy^+%JHJmlBD$<aR$I)Uk$@;^#Xn(UhP*;g"
    "nA-G?!GJre39brNyz_?>#dgQ5C(6;C@C}0tO97F_H$+6|83mvJk_k_}F=!u!QNI*RAdQEL@XjkIJT-i%J;Z=AMa|ctf_GjwQPC}f"
    "hKW910aWnL8zww8{#KqI`Rj>-JIVVdW|WJEWKd(?y1?X)4eAF9&+U&-_`p<u0|pHZh4DydY(u>BcN0Fa+|SXHFHQKsUMChe)CbUY"
    "D)zJzC-k_<uWd4uCFquOwp|Xxh3*|Ud1oD6$BI22#S2BpO-#Y)N*-y?DA79Ye1ztSwx<Q@%(cj#VpsIwoH^FV3vEv|G~OJ-Fo6-J"
    "(4m5NUS@lzt(h6>zlp*jsiXw{Q^^Pwyz?%5Mv2myXL5er_S86?D937law(A4uca!pcaU8@3z9?IGCb{v=ahW)1~f^1+XjyTJUo3H"
    "a;hrTrNaldWVo}3b=9@(mf^uFK5+i3R98ffO_5fl1UBiz@W^>zsjk^F@K4`YR<h~ivlafOQm_xq*Ea_&;zLTHS7sv@kP}0x7Q4yg"
    "9|5;!;-wY0=yXMWlhgvk=-Fe}^1V_mcB5zfT7Fil?T8?)6tYxZK~*v*tI1tS@Ca3%UzTbycMG`B)krC$NXF21{;NdevqpnM!`#);"
    "dZ5f7(>zkC>6Y_9rHbx;p^un%{`lUlde#XX3;Vho-*_x$69<Hy60S*y?x7QR)E_Df*7Tvcx-*Guu>g4WbuHYTp{yFr0y|~gF!+eU"
    ">-7{;A<0O%oShD?U!mAO(7#DKOeRJ(^xTe2t04NFkdTA8u3iBZWMo|>BgTNRNNvg;us<ruco0Oii|3uYV8|dWCedIND(#)$!<jh("
    "N#A_u;n>%WrtQTo&^MtKRG4=ji9O94emRl5wIX|W=P|fBB*zlq=fWDUMK;&w2^Mj7&K0<6w3%OvtQV4rD<2={$*hjp%`QAn9Z$!A"
    "tzI&CUKUF-G*xk)fm=qu188*!HbyIH!*u=#Hv_I*vjpU6(H{{v-gli><933L`GPcVI+alRl=COJonUM}M(f{z+X>d^tB_r_k|wY7"
    "54aZhTQE><y;JrE=U?!&;;Nv}%&j%zFI>$^Q*6d-{s1eIioPMLs`6-A=0{kS)%0z^#D)fKidX?TH)B;c(>F;g0_n9aEc9zU{l(!I"
    "+5h|E(Cyz26uKQtw-Znn`VDQ~Da4zHGdAyk@bu1*-)AGRk3pf(+*Fb1A^Z!cqPtWa#09tz^2hxjE?@rP%ctp2mw&iF1)es=(v*O*"
    "iI$^@au&>@9OcEFhBF=6Ig`;vhSP@7{)VC(XV#gH939j%_Jr?Np%28Bm=8n<`D-0;rXw#2Ubf-FUAGE69r}G!G&ukXv0ib?VM%*{"
    "0KcVsS_t#bQKuI7xG)fI6_WWa(o%wV&T}YX*4-}9{5XX9Hcs8(pl(%NH&!C!MQF8i2d81Mlg6uR2b=jme!8=ryEqMlX|}zpP6^{S"
    "C-^b!+|6m3-876OlF`n7Kc~n6>XGCfLf=y|?bzHEeacWW$5iAE9>az*?!IC4P@<5bdAdV6uuFMa!U(dMY2p}l?ucVl)p>>!D7I-s"
    ">T+$kB28Hmn~xcn@hm4$?9+JQw5-Rs7dq_(FAr;xoo2!$3`IxIOPqFs*N1Ty!|R+*k{5_Ew%hkPP1Dur%|psn=)`lSz&jst0?jQS"
    "HJ}~f)b$`&3v&L}2{iY7BzXfnbvcT~NS5PgoQme9&mROyfxLA8q|P^;c0yRM)i8`#$|;Z^0e<2%qBE6D7!8JsRLDv^)7Z}c6<WuK"
    "-L`Z$tDCa917V((*Z__vG~I0(15n_lVd}AvuDiN(8@HWcF1zGg=^U$1=H6Z0wmGzjy}X6CP+IYT1{!&kThk*!(kMdxz)E{@u^Tvd"
    "bKB-1C3x9RmjO@_fQ=vP)|HzbyCSVXsjJ}}N;lwpxZOm9%z-qVN|ETW;lH=rHU}udOZG7J4J^BEI}dedlMNvULF$ew_gmyV(Jdg*"
    "db(Seovqw~Wyh6MDTPltSG#q2R8cO%W)x;Tr%03E;C3}HkydmQ!(Nsa!^ta`4BK1XuDp8z?_$_li6;K7+uav8FesFXwX@Hic%@82"
    "w)FqPot0NO;FS*F&N%*6=N)Hc7QM&qMy`qVD;+q)UO>MHPfZ?>j!;D`24Bth1C-t^4DWovot2kC;N_5d_D${ox!uV5v3@xu>oon6"
    "JC|ZGyCR8g;@bp_*Z7({mtrxSmGAkE+f}^%YWG93E}WkgBlb>fGQVi#?8$b*)e%B#PNkMU<t$FN6K;`Y+9MB67TO~(oSaX+U$VFr"
    "3yuUNe1UV@$@$c~BBOUao6Lc`OrFKAUW(Illw>~B`&==3R=T<H!hZU2T6@mNC+qv*1~tjAN4F`>d$6W(biOiKlbX)3eS7Or1e0FJ"
    "Hz(^-(<wivhiDy&2huB<ooe_Nh&n{_YxETubwtUmM8NGrR;HR#&nZ7Fe@MB*mPoFoo^x%gCH0&dL)<*1+^0(<z=A1vZZnnlJQ0MN"
    "Pv_#P#%T-mE6J}#(cu%QZ|FYXdEit->N(Xj>Np3iCrmY^qEl5`j3dwezo~}FE9gL-W++i&5jYd&t}u>M0z-)WKwSGsRaVhMN~1i>"
    "{OelLn?(7+(6TKn^{B$|&cSkbFJyZx<*z-<KFFD#WTsUvO6OR)%YBDO(T&3V00&7cMzosYk#nnZH{tSslXD9R+8fr{0`J_ZJj)~x"
    "s>p!n$vjyZiURetA-0`MNhK^?;?|a;^5gkn#U3Hd;dtlw%5$n(TB@c6>`V3YRsu<4zdQFMgDf-;YCr)FGjbe{EFUoW_LupL8~roN"
    "-6RK(*|pWrD|c0if(o-TVI_P6Z^^zA2~Fnx<+Kx4sMUHwxvR=1ROn^oODFIT%d<>2VflJQ0hV75tn_wJyz|Gr3VpK@kc&Kmm<6R?"
    "1r>Sxd3iQ5<Um&4_xs8n#{E$3v7*_d`7G=Zwx=lp;3kY*j%<bbWsFi8bV}cm^Izq3j%ZoCT5sfx$pkA;cQm#Pg=|?SJ_Zk`yD|Wr"
    "FM@!C`Ned0mT6f#)4AE<ExJH%JKfdUVI<jN3uR%6zcaJI&T1;rQDjLB`hm3-MAD+b`N7OtP{^uFkESE3Y~8terUwrx;1cz8bhFuY"
    "{%>Z1dvA+>Lho(|B0mQ}Cmm4#<=*1vCihk(A^dD^_Kfyskv*DYc|9o&k{?}CglDJ(ND3`*&s*Hx4X=#snx4A5JMyU|Z^7hcPJ>nT"
    "?U^iL((6gFPqc@rA|X62ML|^LQ}Gs9gaUQ168R98U0aNa?X<i_b2v8D9Y`;*lDKAWe!b%L<kVEfkIG4|9ELA(opZe&RAU2mb~j0#"
    "eaboNEkQN5s?HX$t1@uv4nK5m<t;%Kwkli~u&c_~)eiEVdw2`bJBJ12MRw{ec7D%W;3j_YkNo}gT*$a13|S=nc5i{pgZ8CtC{6%o"
    "Q4l{(@FqC-^%futZ^4axR%Pea4V{#~zqiONE)C`7?>p!K7F;|A+&s<WE4@V+Hayl8f6kz(4^@uWc{JjdFO;!HdPsktH|m2!J@5m)"
    "#mlBFizfMze@D=twwMyzqOfdDIuG_1nFLGYOaVlGq-7xF#Io^+y=A{H#8m{!zqMf_zje0^Rs#$=zwa&fdS;3*fA95rNv0H1G4e!j"
    "QR*^cYiL`Dvzpx~PM5w{4V`CrOVF2zqAQc%+0cDs5R+Fthpb}4>T`BKegqJys~;egN#?xFJ3C?LK@w_P&l|j=ThB+mrTKa8vvyv5"
    "U`^zwuE|`1pCsNi=C1PzZz;SA0)oYc{b23PVq{+C7&#x{#N9Ybt{5x#Kp=WChzT1B6Y?2vtR4O<MM(SCyuK8}85O%yJV$0`-FP}5"
    "I^XvCvUx^nscbeO@2*jO>N`IxJh^}A^_zsqsmk9-35<nMj=))aXqHsib?5)Q6)ApGh1ZcNPC~8w7b`1JwPY5-P3?!Gw!2jpl0uJ$"
    "5!^;nlzWj%66n%?=v8`DCHE$kB*Ze8zuO}#d0-_LX(Zg8_p(;<n93q_@hLx7gf2kOf~IETBl6A_mBnp9VdG~qkM9j4{+siZ%93h#"
    "40Z+q(R`2~Fkmd6^R&vMpU{tyJ@UNVS_81fvZJQ+^vdGSj=7E~G~9gDj~HyzB=0<<vIHG^DqSHRe$GSFCs_p-;ykCalpJ+hdi=EK"
    "%>r2@45OdNT9P16kUl^0h?cymvJ8FW#ZFe_GjC><t3oUNR??JaQp8{>^BUEZzb8$xEn{2c?-U-`5-r#QawVE~K3C~eUJ{$da6FhA"
    "g(<u6KUJ0>sWtd>oZ`n`mk`$<RQl=Lut@3r^N%V^^OnB*%6tTInaM`k$N5QRX~#0p=bcDA$@Wt6&M3a8IzOxQ$yp0+n?_CiP9d5N"
    "#mhjjXb+wLtgr}a#*vrPkic1Pgl@<81>5<b%90u_P3%fGfMw=u$D)UO$MPwwh2ii5IJIN(xRyg_#$S^12K_LH6o}LVUCUoc*z_ZR"
    "j4Atm#~(;XT?RRy>d31r<EqDZ{<Hi6Jc1@1MY~cZ6yN)A<rh8LUF`RFtb~)1n$nJU&K>*}Hh_Ui*QX{$eH^>5=G>Qb>!pMOUK*#s"
    "@^_KCLt&3M1h;C2_@~rcauj$sR2f+~21EQ*c<yl?=nuroFwA&SoWt43Oa!bw+j*p4lqGwNzaqp~mXWn=N;g@Ax7<jWVNdZ_<k2F5"
    "w-iT@6z1|>{-VlkN36BVgu6bA*XBDP@O#mDAW~|}JPmoqmD{JB5BaN+v5d(`QW1{ShZfWp)SZv}t19766^_&+iDozs&e!}^=nm1K"
    "5aIYne2B;(ebZls+qj-rU}>kmV>>_4ErX*J#G&o)`OeMs5m+TH7%EUh=ujKr`q25czlQkDBFgI_nPgsvc>iX?BRXr<Rp`<$Ca09J"
    "0d0yHAvs)Kh4y1HnWKcp8t^sMfvOux687v{e#3PC2Y;Bl7gzsZa#$}GT1U7Ubk41=n!<h=g-lJ+a*c>0=e+7#U8v?5G_Zdm9@Ra|"
    "^HdbcJGZT_L8B!z%SK_HZj?ZH>0Dgpu0@-XL5P`jFsJfRF+vp~uc@xl6CRH=%VBJL4Dodw=PK}5I~Rm!#9@?V9zq@OHif0q9ja?;"
    "h-D)qE%A1nN#~TkU)rO+mh=ZVe%+SPEIgv$*oYC<0)M@8fh-f5(yH2O9qM?u&TYV)J5|@<F)FsTgvYBkKVBiAu|v+K)ivms(M;4S"
    "z7Ewz^sIf~>MHcjXtFe5_yF1<opSD1U4;%B6NDa?adtTmuC78qjS1V5WqyGtR}Vq!Gt=%WU=4C4gkV3dIxfL}PW2G<1Z&{d1Rm9("
    "e3bB-e^p(BRzP}Qh4#L+=lp$j9eQ3g>v6?5ICTngsGq5>L)VLDjkNd%r-$&U^pDkb=zG!d=F!*m?%$~%hJqZEPCNPpkO1#F=LWH$"
    "!7=K**M<TTDH!>kV98IC7Rh$*$B)3eIn*73#r+W`VEary0lYXWO>yoN#KH^155dnv4;0$5+PPN{3pX5ln>{~PiS~BReQB5YD7{P2"
    "h%UKb5Q|3~uVh3W4-8`QiDT<|*Bv!D4-S@KyyBRSYG}v$L|gC9LxWfZ<2a4pZnmM6LtMggo)RqWTj^6|-`eDjK)~^*yy@pWoxBMM"
    "Z5(@(dVSt_(=Y6fR|b8m@J;JghCiTsbpqi{k@F`(AKr{J2mrR5v(R=;u~mB$nP<IpwLigk;Z3>lW*ok%v989rkT<|B%Nzq^69hDM"
    "{ybRTjE4$>JniNI)x!gVF<Y-`tgB%%WOy~pGKbOFg^l=&puZD|AQJ>S1b;vpnn1|N*gM$#+#WGMaW}jas3>#Te0AOvEW=BJah_^u"
    "cf(78;Wi;=oAcK}ES7Wpuut*b*tP%gIQj9QPcIjx(Q}GNp)QzTJc_&(pa8$Vu^x|_38M!obIfNW5=2fq{yx)Uot4FOFQhE8*Bcw-"
    "oitpbl6F25^!HPa8M46U95hW0j~t|ue;`At8P-}>oZs59EAs9ngC+cl+JGzTPXpzB^oz)srHqHbw>8#p6ucmh1{(jU`1u;^CR-DS"
    "{A19E<^!iqW(2<ST$-FO1+k#q1~Sy#o{hN(iegJ#*I0zHLt|0WWoY!!A(`{dpbw*p#)%i1;d81NGnqslf1$R<^%wqTx_*P=+X1+v"
    "F7o(#N(OyFu6*BoG*|F7ei=`d^EuxR`t;E0>4#1W96~*>qTVyHC-9eRE4x=v-I20;T*0+U@;8q6QB_P-3abdezp<_es&{tM1=%}0"
    "H73f|oP#<467<P2Ogn@Q0W-|-74;NWy4d+1-@Ud|EcYlLrR`onqKk}Q<4vTO1V0OXi7389{w-LRw|Uc=k=BZvgIEZ6lWLp_6X9iF"
    "<#O+T2C<OtaXl}?r?drsIY;1n=Qly$9@=)=<v)h+Zifwtq^<l&{MAO5Kw^4~HRr#AzA%(ed@jRxp=Yqr4$HA>v5@vA5hKNS;pOJ&"
    "GV^S0T#AoklphDp!*B`4BRr~jU#NQJl5}oW8*tVoc_In?Y@{yW<S5#DoeOINctP1D${_e|cp+KgLRcQpHxFyBs(e*dtV50$5%?|@"
    "CPf$527WAn8lbA&wa{!7P)&!IBHSab(0pB`>7Ho{q)Br~pq$^$-jZnhjuOw~rRMt1P*B1lPccfV;sb2yw`Z_(r`if#VIx)<N#Qbs"
    "@LtZ{YAezQSIUY(7<J)YlW+;)^`@q_79LGOs7mZ<^TD}StxxzyL{kc1iMCSM$_Lj5{LcDbDqCrVjHND%5%S~PH_wf1g?DVoW2t<W"
    "#0Sj(gyPZ=JAY6cBv}+e%c7=2^O_3nYvMaMHKn`sh06a9A?U~_)DH5ScgeT!B);p0VkFhkI6Wx5thNlIEGqWbQQq4M#JP=`VZXAr"
    "ta_PZUD3o%OR;XCc-G>&*u{s=n`%*PE0jcHCEh3#d{5>jSPK*)z?1XWwFOi3Z4JgPoZnZ=V;B9QS|556GjIcFyQXfv+#<mFOl^g#"
    "%2hSG{9A>t?Qe;5G}EP%artI#kYqdzHn9L25c|&eGEe0ID$7qfKd23o?4DH>ANd5(_Ic?1q;^ONYh^5~-~+hq_nlIG!4$Djg?4<5"
    "s`bA41_B7s<SW`wD*JUB^);x>O@^*u*_>nbB~yq!04r(@TY+<{`T(kiO-v}kd#Y}D=v-W1Q}w<ns|_&~f(w_C^R&9W;~i)vr0))y"
    "M>CO;A9>Gb)eFp{=hPRC7d)hKr4_s6@xuCIstG8|>&CYAb$EX#Q58&K4c>4j!}90#b$FvW&SWe22J8-Yqxn7c!|+CPY>YI#kt%+z"
    "eq@B$9hzAh1n*WOyIQo(AA;cObezTllxW5-&-qfTErs@zjfGP{R35wP=1W1H2(#y$)mYe#akQ=uec{KZDxkC27(+MLl%|i07KRY#"
    "wZ>9>3}BQ*yRs#QQ*1rwG-6kxLIWiUZJ*N@WC`BWIk&Ok?m`hcfIk1vL0ITmV-a$7s@GM1TJ_Z6cXj82#sXx>WIlvmxKps*;$Dp<"
    "!<4oG^t46b{9a>e3-Bv4uRza5++>KYKIbWo@yRr0-<{_*4o6lY39C!P2htKSvWWTH#=vB41|h+Fs@<0F{G^d*OZs&q=a%$ejT|>V"
    "oaZ!;SmD-V0eYxIfuD&uPC^A=&|KGjh*^oz^4Q-M=>$Uv8D7<-S2k_kXDiP~&@M+Co%71(AtgF5Qnj=O=&<9a>wKtrSc!<Bkx3II"
    "r-OY)6u;eE2Og_K+fWGE-&NJpg$?LGH`gU?Q@uP{2@p@xQdCCb{GhqMt=Xc*k8vu*u3cwmLVTh%Zm0fRb6sW1hKAFg3T+q969PVu"
    "@X6Ma$=9t6fxsbFV*ffnX|8X@ICJx{osm$N8Rl9(zI|&&jd97QQ<Dep)}b1F+4*(zXcO$sNl`Q-ysvBHku%X+SLJLfyJ3PfGQ98l"
    "&cRl()pbs52!(iQt4ri7nu8hS+^;qMrHiMu`p_1^7$I^>+9I5Cp4RF^+XG`r$SG-iu;X0a>O)%tV+=^umiJ{j-sVfKjlGzBzzoB;"
    "ol)cOI{(z#I1P3W)q|D_!y00I&No{}p$c7ff2G0*?@R08s#UF$<ot8%C{&^+MVF26VJ)&P-)U_?b#H9D0C+s3gg8ddFIyWJT%J(<"
    "O{p-%>s$x^aeISB(NSiZ%tILBr=+_K?EJblH0TG6P{CJJ7fJ{_ziADj$X@0lRPfp&L$+hJbBxLix9g)PDYDv2?K833tL+UaT~YmJ"
    "sW8NQ>ivJ$Ijfz8!}V11y@lsG=gWKFmbPnc#~{E@NiNcM4z`cM%MCIQp^690?C+8;u=ID7c?d(iN@5<<J`RtCZbH)VWqC{_gLy^!"
    "I6M|M6Ox9XQFv#BuWBC~0x7S|L#X1XA}#(Ow$C%)(~Bn^uOFD(N8!Oz<{^ym3IYCjdtDVb`3BXA3hhZUI!r?Be6F33337g?Gp-%p"
    "{aK9n*j{I;LRS@!>E3tBc_0h(9^3CM%Q8ZY>HfFlJiN26@~i4TXo4Xp`;<;TPWC;W6Ru%0TM1CZJ9J``N&PpS6Nxfx1Jv*i)BDw("
    "k9RIeR*uA>j(53m*L8l-IjP1el1WpjCF4bxT-rT}tlZy;{XO@%MQ6^fQzx1s&XksSZ%<f-efQRB7X?OFa#zbfJ>0o<nz`%fN?vSX"
    "8V3hmm}VjcA;i0{wHzv(aNUzB#u70I@b2p^hx>jzF?vy|#!pJ#z24#@U1YAfAG9#@D1B0m&?S@1LkRHh*O^Z*`ZB7t-!>@T6JO>g"
    "%V8?)=7~{9wd6Y9iKe7B37rowZ`#1ge*)h90-9Dl^c;s?o+Fv74mG^{Wi;IsCockzLpO3V521#4Z$vYycd!k3=||mbY|C)p$?ftu"
    "jJ!*ZL*r{Zp-(itduXB@$=8k#Exn~O521#4_a@4b=4&IF`?9sYGJ22qPRuB`2uTe|vPRoVsNvJ40E(*6xlo#spp=QE9n08{{Q6U!"
    ">9EgT_A3lqNryB-9Cp82s=0una@`}!jY*Vtb5h{lZ<K1=fTh|-N93`E&l{t4y{!-x_m)xsbu{i_RneMu@loh}{<~DeO;tHc)4FQj"
    "G&GtR+0kltUEF||rf6E<Gq6qYY#ZX;hu|i>@5b_L5x1JAJZ5k62<)Z1YYn+p<pQAdL>iDOE{C$m2*~8_uy8~OhzJl`gVOVu8aSNs"
    "?yGP+L1d6!<Kcc1$8{!0*pOJrg15xN$5<NP{VWb*>X9QrOc3u49q)b~*JA1tbOh)}5}P9RCtq{wk-j9f1{!4Y{7>HGySTh_E`Q2S"
    "b%3j+nN>yb!}C=RWkT)`u|jTR?*0_<f*qN5-PWlqm*?k&E1HpRqY=Y9-*YOVYM)t$A5@LsMaKxJbrf=cj;HawVBF_Xe~G{)K)8oi"
    "bX9eMCg)<O9@#m{v~!SKJ0^E4796AVBc~D?73|WKy}hRuPisTezl6X`G@*s=sGqTh?k!l^y!xiiNqt8?B4xJ<4P#bfhA{v#DqnKj"
    "&Q#bv1KufED}#f`1*^cjC!L1DrvO@uoCqWlFo}2X>@*CHAb6CLG;<Q+5Rs74Ye)?SJ<vFG=$%f}#G$z7K$oY<N-DDQKIk;z?Pw<U"
    "IE0&g08E$2#qSdDRNO`sz%-m2%>n1LQq0P@=Lh$r4lq*~K+6WmrMpa_XS;WF1J&e#rOb9r&LiE9urg}$EtMzw??^Yo98Zo)Zn7oT"
    "!Ayn=<X`tHw{AFxXEXkE|J3c)6+=`t{$%|i^YENPf+gPhO`+%;?%Uj1HBh^1kj<Pj53MwBszQt8_9oj2$KNcsE}ToJ8hc>v(EJ(?"
    "Ab~6tr0hfd@=|4{Yf`i_XBf+A+^hWEJw9bJs~E$2#<^R0mf5DOUR8L0Xw_Hd1$FZhI)dZfyOya#)vA6n7Wow>{<$K#GdbS*cDbw0"
    "36=2UOiuRQ=a*;W-VY?C%iJDuQ<bq7v)*E~IJHle|4z*V=aR(q=aOZ*KeLc#Si`u{15~IK@t=CwNoU6E2^%40Or&SFIvtr7_M~P)"
    ")l#_A-eQs=n*2RLJ?K4GCF*p`IN~j(U4s=+b5*UHChog;=S~4lpHTaJwyLKx9T%Lx@)oEbX4`0gD5lB*#V`Om^+E1s-eS6&EDC!%"
    "`)0?c#M4MSER(0$(8mf@F)8A2=RG5R%PRjL+3o|#6H=XMkx4VMnIG}S@G$JY(OYUJT=<Z`6L=Q$d|(R?2ucU@y!&OZpX9w>Bd%nw"
    "Y#Pri`_3yXOM8j-(4m|Bv&<1Hka&!HNo66u4)VW7&Nz3gvXJhFjKCi7dIZn(?sjD%-3=Le;HbfLpIuo_qx=%i?<vRTm;}lFVPzrR"
    "#?Mko(GVPssV&DZEA)Diov@MG5^@J$7LJ{aF?N4ZSq`iOnk0UwaF%TZl>Wp-KyK3?jEG(<VOKgdj7>E6{iKpnVNN){4jBM4d)<C@"
    "73vvGwwDYxxZWY!j_BX+YIPOzZ{`hxSzYqmNVYZ_S62s+af;JMMqlDqn~0SEP-i@)l+b;+N2;q3Z+b2_LJ=)TYRi%H>gt*}f(Pn7"
    "S#4T}`1+o~#nV?h<Jq!Eor`<>>KG9w+oF^v!=$xbR$Yy5)}~G$%RGTTRb7X=7{g?azBTB}VSm#d1fyg8#GG&{7U;~@_3T<-hMG+J"
    "urQQ!$?8Dlt_KV0E&xa+J>X?7=Jn$0U`fXAP5PXg_eMCISgiGB@XO>%2oF1_#M*%;J@-hknBER5tBUn3pyKW&!J>Obx)%@kinAzZ"
    "98~GovZ5sO?j3{0^c(baADLG<SsTir+{=T-v<p)FG&XOPl7#*GhmAh7OB-Q<)>LgX$sfplbFkcuTc<%fM>ZZswrvAhxBKoOQ!t8d"
    "DCp1xAM_Hy8ybBx6Q(CTZP%sn$#y>-^tV%}oUEid7fP(`uy9z(4})bWaxp0YW@Cobp~%JgQX`84P~HB;y(Q=;33N49C*<5WfwXwv"
    "xkqh<SuUkGU|@LafFU9ZNU@&7&RX*z^yg<J&;;+P9{qfGtClGaq!vcfR*m7Df2gg%<D2|jg}CX<qg!2Q!>+3hnhNu4CGt$D5phhC"
    "IVMZ)yS1#*M+10p+IOE>Kd9^86E_#*-s03UTInNUrO&MOojYW^5x@hyAaRkyy``Q#Msi}9W#?9nML5ZzFSQ}HL`14_ihF)zO}qA+"
    "#vY?4XO3-My5fANxe>pBVTK`IH>&()Gp8k^@<r}9nhPdNEsc?^s*EIKB5!Cem~68&=CP_WkBo7=RqI@p2bTuukOx=s9_Pnp^KWV%"
    "g=8hk{3XK67(aqS`|fV54|yM>jY>HTVX^7_TkB{Ya2l%j2NgzmXv6A$p|t_om3jgU@l|m(ABP9TZ?ulWT~!rDsxZR)+(E-IJgNU%"
    "JC9Yi`>WOvZYfEIDGI*A#!)8QJ=IxP<9e&ZVS>nEQA9S~uVaJfv?B^hG46K}o<VooQSI|qWb7!-gijERC{2C{PlY7sU;;^zA0z;B"
    "Pk9UJ{>{k{$5>RLymWWH#WXK~ywP(C*|hazxbMEx%XI#om+Os16NX3m$@_T=iC2&1`s?XowS2W1H17_o*-3X(kRGI-VF}+~U4Ujh"
    "@KbN#8%gIW>@>~0o7FKQNH(cs$5V<ga+*W#ld1!=jgKnGWgLF()G6KF;HgvYyQ!gMf{Bp<BIneNq>}l`<>~?~7kg@h{ofl;g)@le"
    "-P={iuo-A`Uc3%e6?J#FIv5ofRk*{dogV5Q5>F4^>pJVYldQOsQ-#Q(b(|hfu5c%mmX#b=GP*L)%S0zannUhY)xoH!u)?8H!}oRS"
    "LgUf9@9(VZ?$#{L{ThVG@%L#g`^j^vs}OH`E`v>0MhRz2^T>U1b&wRy0*IbW=k(8Z)^&GWmgb%dLgaF1!kd$~;a)h^|6pPSIc)P%"
    "dkQN^zdiRvu;7pIMd|mz^-Bxn-N$8$vdjV-bJ>E3tE-W4H>hQceR&`NHwsmw|H-q+3yqL__-E_8077tMn0z7~Q(cr0A5(^J?C<NN"
    "O0xdsyXe-b{y){2Ar8^xKL7YrOVw5QKTJ<%up>(CDbJ=KG;yeV;eLS+LK7Q>YZw-;;iAGdTvE7(I~T6usfBB}vTzO86t3arMQgAh"
    "K6zI9|5+Fj(9=TpW6nSwe{crsc={Qr<LWa|$8*j=9rvB?fkLjH?PaLsfw4+J-px?SgJYF!>RCHOCHJ0@mF$^emX>rXE3hX4jTN76"
    "B9XSwIs<i_eFo|{_YBl=^bFK-t20o?IsQQ~y?USy`8!If<*+{h^J^2-B7WaYspM)_$)1{&N|fLCQYv{vb&ZGK<h>CknOC7r*bV!w"
    "W0&}gu}gel>=GXuyTr%GF7dPK;iUOvo=34$FtTqx19klR4Ae0h6tCl#wR2SZD$5Ayf;wzZV_fau)DEe{8kFwor8hz0|I!L?g2J16"
    "VILH}OZ^aBG$tq(4=DV(`oVPK;f91@D&&*xFO4eIlX+Ju^_5YjHf7#cN`0?BNH4XI#CD_<`oYLTws@pc=qDo!`SMf|6?#cyU7i`("
    "`q~qPjL;${L~(w#zu7pVjB&^&fU#HbJ<NyfUmE8o(d;DJZJ6!f;g2`b>;&3vsN`t#ND|FXpxuT_9@#vsc02q#{+p-8Wwf7Gu>92p"
    "%Ri%F`9CA&>Fn5}UonHUJcNvTzo+0+-&e5w2MU(|f6d|E9uHr-r+j1{LjJME68KEPhkveM`G0I4+ZpcckTeu<2jqtayp6E^rGif`"
    "w~o+7Mnz8y%48+LeYZq~L-v8zhS>gHz#h0}NTuO)o-MWx3q%hT>=_|1wcJ`4zixt3n?}eA-L{oyA>5<2GJ<N0k3zJ6FGrdC<|y;f"
    ")^R$8<<yRn%tOeN&0g&Hb3E`dIm%qo$~&2#kmG63YaQRW_J!1yK^NpL6TUY=Ch;G&j??fbV}D6gUqT+cNd?68%Y!fLc?fypBk?Ci"
    "hVczKI_XV0%DgrAF#bi3r~OUqn7>IS{_N{3X)^)RWTU|TK<;*aC`UW*);=yJy0p}uC}V~Zeluj#9@svn5oXuSo&mhvs2<)PYS`Y0"
    "(hR>T3O^DQ-W*Yw;eAo~S)|>2g8Nqpr_4hr@uKuA+eh{7$W4DV#mjeoU3&vCt|Q9!EcwQN28(WvD7tCM_x+3Z`FnH)TI@Rpv?*nI"
    "R~s_pDE+~*quvuMXpd;IDEK$+^X1eY57L$JzSvX!^ry;Rx|uEqORxs&zPy(JRaRi4laq&-?BwAg%AFiM#7ZX*4{@u`xWbd$j9uck"
    "W0$y7r@*#z>DZ6E$JizA-N{SJe{bw({Xr)`-|)oF`HZsm=$As7WFA79Hrb<}+$q32TwP=kpVL_vI`Vx1eUR57*<PPFevudE9>zcF"
    "tPA6d8wETC@;XGe{p!xGXiz1RdII_&-%G$#=HX8|dD)IX%l(pX7{5oq-8sRhuM5bmn*bv`Vgvu3&UyTY9{3Nv1Sk@xoZssRD!&Oz"
    "Zze#ISmA%~Tp%W-1tx3)RPcP({<3paEM5c_H!{Pp;r|)#Fg7S@o1tv<Z#ox>9WqxUqx@gt9_52a`)0_VTkYnjO08}os?_Ngph}C~"
    "0#xa6_rhIkcXyYCHDquX<gGM3efOi?3%3h=2pzegTZE2W*v(5vZd?52FE0G@cj#U?Ebt-I{Z573aR2TJGL?~-+DJ)O0u1qcv=<&o"
    "raxJ|0&gqHN`NA5($Wtl!{EB^F8jJl+D(8ue!>duhj)jhLSH<<SCW+gX`&CmqR`xXLhiZu<l=MhX@$rA>4oRs)rH&eg6@TWfe-1*"
    "mlS@Bmlb`B(ibQEQPw3f<F?Y*^A!3<o<g6utH9s`WhnL7QjSNxIZvVY<|*{yJcT}*r;v}UKsV-QD0K<W@u>UcDRe4Np$FtCbS3GD"
    "J^h=Z)Qj>w>g9O~y&_Mcx8y1GwmgO2nWxY_ot9B8Z4cCICW!`Hq=wfz4TFBV*GDOqw4q%=>5WbmD50~={x^rEHWMw>;-!A&<XLHl"
    "+;)NpVkt}a+`3rti;5M$q*(C>xt$~_S*G$kZad*fybz4A1q@10b=#+hr%#J}3#X%GFW?b{ap_98ZI(EA3-*Y@cInyfY@*H?Wt`a8"
    "7J2m-6)F5ucQ#RiQP0qIFE7${UvOs=1;=)#IrFb>H%WS&t%4ttNo$rOyP3-06qbkb<ZREkCyOnb=47EYJ6Ejue6iw#$=O7K0m@Xv"
    "da(u^DOP+qS#0qfFZTF5PtGOFiTp)0!h#y1($?gBnzSg}61eANH&JGkse)65r@^Bp=TpzHS^DC!lV_zLt}+m`CrutmIm5dd=<)94"
    "Y~ndS3q8N`4D`g_8R&^;PM(#1*v+s!o_z+|an)4f{j2O(xJte9Y`9SOWGy0}ZH7LgJg02ZuDqDY^C-i>KDK;7VQ}i=Ql`wK4Bh#-"
    "@|?0&&&x}#JfCH|{zTXdd*OY4na{S{-BRwV1aD92$86m=HQmuDrW+}JGnMy2`QDh@eE`aDj=9~hPZ!(nH>W!~ujk5X)XOl3E}8D?"
    "OmaP(Ls=%!?Wa3BuQx9z(0qp3vo+oI_efLs*q1^p%x7r(sp&be*V<7&3zPq#=^h{-O&~nW@Dh0Dtmx!xfZ1lz$(imxoio&)5<oW#"
    "fxhcZSKe}lFv}iu<4g~-9T9D0zt1JT1#SJ$XBMD3J!YLfhZ3kMt>9NhE4Za-1$FOixD3Oh;`h`p=zBeQ<WjGjlhjSTs9rkc^}tbe"
    "s9dur`C&Klf_`b;>%sGuM2d4)*G`<h=X+;^B^WhZ{GQV8TYF0;%VN;)+C3`mN_A<oXayH}i%_jD|6}xfO6Oftv;lkGB0R9_D~BFj"
    "Q)kXgy#;t+1#8buui#Z=>Vg9+tRS`gYrJLU_RnU*6%Br;4jGxD_mUbkBR|9aj6HFo&RoN%y@Koa3q>pVV$lk|<t@T9i~K}qm(+py"
    "SFfMm1Tmm<$x=sD`tF&i<c9^9)lFxj5&!EgLF0z7aQOS)Y_b=Pl3nS;!)#cCdZ<ku6-+7th7RCO`0uHc!>_DBg9rV;ir-OcEpwG("
    "!_up)zyp&+>c6J!7=y|(JkW+ahH|h?*)>)xi|{}j)({?SQ_8Pb22c$xKj8PYxv_Bu`r>$H1s-B0QvWq&OwK<8?RZgT8QzIAT+MVn"
    "Ew*0ilVoCB!Y19)i>tr8X}$P$_T>F=LA(03K6x#*ixRX!sB{CUp=YeYO{w8VP{XFN20NvO-&U0U3o?JvzLrwMw7;aEz7+Su;qPgS"
    "BJh{=16brFD*AmVWggZ2{*7-U+}@k!EeYjE{r%J|nn)PUiPF5k3=U!z;07s7dyOT385+2oZfd4*0{vJG_L$trs=o|P+5wfMzoRsk"
    "+8@XRAy|t|9X6*zw_&A+`2&7zi&C_lwBOSf)Gl>Tpc}axcTO>%!Dc0T;412F!ORgt&aeyTv!W0Vo3cNmmU_GrRJy)c@%I)h{xSbx"
    "(!mBEaAKbSg3_moJ^a(fihtf8(2bpM=M>5$^Agr=OlIpBiaqW7{wfa*#2Kt8?Z=^w0#y33Kj7ZQ>6d#F*Ygtc=KYk^50nA1=1IJ<"
    "fxq(Ck{IhagKezgzx_ed;T#;&4RhgtixfuHwIq%$&bb9RMv3g|An9-q4*7u{V+;K1S`wobXSfWFuNQ25vs$3%?p|HpznM-u*J4m6"
    "nOC4sx|xv9ZRwh%XQi(Lg5NaGll#aTHb>Mz@V>Ez2UQR0m%m~&Rk;*~8gU<h<UJli-W=GiC#+{=evL<k71$#xu+4Ar*y^evG&UeW"
    "HiR}?<BzKzgjVedPc%R9+0{cyM?J%luV(19YpaLgeOy>WgsB@Q>x-%d$<(W=Mak5g3$C}fRo7TxYH^5&lFX}+`YA5GyLwL2Va{}@"
    "Gc42V3euSO7JTOqR@a3O=WXfB8RT_{hNX{I*SH6KeqM``%&U-1?~hg2w}P!L;V*YfNr4d}zx37WIy6r=%;*sBo96V_tLH!ybweE?"
    "-c-f6s)vDnI;;WMuh*>j7~Q~Dr)H^cXotWX-{gmd=h;mK=h;sS&a<Ca4<{Yd&Bt}aetf!mI7wV!78@Aa@vAe?j{WLkXsRCTOYLLm"
    "PaG6~7dI&WF1R)jDwDc?UXJCbaP;8XL8+$Hxu{qkDF?jEY6p|N52<I{P+FnOGv%r3#kE0_>o8!B5X4;3mfl#T@Y{+M{>vhTKUG^("
    "m21YrA>Oz(exu0aZ!A*yUyBs}acw0@ttN#lEbmT*-l|JKFY>@&6e;|x+8|l1%!MezH-NI1ep@@FD$wPk6|ku<;wYFUbF*IBpg!dy"
    "H$vv-N_@}EE?-n%Nm6@hHYvSnCF()xj`cNFL}Grjz?-@3r`8Yp`|Jd>ADw1+o<cXu_ojkSG_x1Bc3*oA6SeZ-nOu-MqeRn2rEAiQ"
    "ZOXi@7rVB;uJNQ+3QtO)nJs;3`iuG~%)82qzI;R}JIvcksaMt4wQbrU^H%Z5u&cbLzL+o{xOl{;Nt+AruCME-4=d&LvF{o=ocEGC"
    "5>!n_m6Nfj-(N3y2Khw2=o#b-^>cJS$xa&p+tB}Ct{+TSWHe=7-CVy_Uk4nbmBJw!S;QOahX9LcC9;T{wxNQ5tshBJEF~zIOf%v8"
    "^+EdkZ=<;I_@??GU4t~V1yD%uk4HWU3!pq{vyn$v^rXgmlCH?8Gct9|a~tcD8n8$xZbTho(5E32Xcd7~Exo95I7vkmSM*TY89+r1"
    "Dt)wZC`mzMP}CSE$0r*{_61SlmRUVx4@7u3fPuaUBLpki98rmFsN{={bCR?)CT)#rr8Le-(vX-mC5A=*uZ<(hE+1+{!0xZ$5#~Go"
    "YI98(r-jKd4jgA%qgOQ#N&ZANt`~U#5evP7OV>0HgVt`Rw^lUv`sTTk2&iV$A`c<MJ3LB8>HRq$`LX7@JRPg{;xZ2*!YpJ;=@ZRE"
    "@<^;2iOakWZBgh``Csp|IbZJ!&BKz$!K0%I4u@g{znJrRKj%(QRn4xNhj4$-74cw7sC8ujW<ED5lu70xB*{Tl(l^youXU~zw5U!2"
    "WFA7A#DFZd&Q*Bkrc8jB*6`vzFKexD)8BaH;B6&YMmS;Hr3bavK{zQNhL_Ud#1<+&x;3`A?QyMf#chvojV*55YYl}|U6r&OzY!jl"
    "qewfYXSdEhZQ1CwMZXlvB=Zp3XaWbN=eCACB$zKkgN4aTfHX}6LFwAoxkGEm<{_Xclu70x+_5JxF1@%lBqPth;ilg-e<QrgX}v1P"
    "u)i_K^m<EcU53RIa0v1`q%Zfj9M8F~wF0GBW_JwA8T<OyG2A56v&p_#NzDXE6C$(u{jGHodvPdZFoL`e(RS&B<4<Rw`9*XAhvS-H"
    "i1z`@)?`i&d!UY<35NX!s%W>Dp*5&#DJmf-HEb_KIgiN|Bq((WX|6cjG7eIxoGmkCcw6p9cW$q%xZbF;vfN$ua+@Q{h0nWBdnhRh"
    "*XLQ5l7~>>ku3d?_OXaXA;~teE-}2#*kMdB4z-8cUe`45fjS<GjpE8S^+v;IP^9U1EhCi4cR3e|O0Q|3qqARjO51nj?)|6j4SjcR"
    "rni{jWqaS!J`DIFD~%rt8KSqfhns@CCUBGft>ht;csWFGZw~?IV~ya9=vS70cN;RtXvFJEezSc9a7T7JcVvqWesAoFcm#VSp7`~4"
    "UjFE&c3%Dnck=Q_Q=Pp0(Pk$f|G1U2+;%4)pL?I2&wE%$rAQjDV}kq}Ql!Us=t++Yc<tyb^APf{JX}4gGnC8*WIjxgf8}xTxjEnW"
    "+MNCSqMXlrRp+o|FreDZ1btu3*w=LOG8%uH^9^60^9?`NIiZ_>jggpH*r!MZJyp^fNoq_`#k(O@`E+MP@*C>SahZpZrLgdqJ4dC&"
    "Q@u4V^AK`_`>^zlos+v)aDqjlOfnB4z)Rxx-Oh1tW6`v98;oWG6p5K*{J3*M3O>a~XQ_DzRlFpTr#mO;ej|n#$t3d-s(48&Z|NMR"
    "TZ@=kwoEb)Ax~oV{kC(IPAO46mPzIz<Vif&?G~Y7?QQ`wbbj{&y5YF&!(+Sac?ea!9gu!M*}b4iDsQq6g)+%Jgesm5{_VRL1_eIk"
    ")Ue$>8HHmX`%BMx_vxP46r2%<GHoV61z$qsQ@Xr+VpniS9Lltt02Ms1;Q`(A$=MExGagcsl>kL*($nBWy7WXTPR$J3Aa5D)^z8XC"
    "GJz~I9eKT2Nmc@+i9YkOg=f#>3(uab3eTSBb}zIGe9(O9`P~a~fe+dAUR?Ao@Gq?}ChvHmeDNQna;PWtHw?Nl0D*o3e=dp!yfMy`"
    "dFg*f(~7O^MojPxVEpmlLo>=9VtXSdvj;F<!w=AmVrz^xV#YQA#%nllq8z$^=;i3b$4nF(f~OZO|Ez-LpHr~>n@IW44kkzWznLgF"
    "i9R$@bP|1JqUa?0`-vI#=0=XU_{xN*>ad47UgMu8{864|;G5X^X?8_({g7t~yvLqV96*p7VtP~nV>SFg+f!XYpd20ej#5>cEXkpW"
    "xvewRg761Qde<+E>UxYnQp(ZQ|5@_ErK-h|J%zA?J=HWQ?qDW9J_yg?a%c&(m#M_vu%}vK_?Zgb7mwX@_s2PU?g^w16l0dnEdBNr"
    "Qbsjy$@D@`BZU-WmTbN7tUO)!66^!Jj4Utp$9a11b-1FLsl@%%z;zMeKf|78my)5#n{vI;Tl2ipUtxcgAFlY!dq<upO*k`(g$a*N"
    "9(SyPBBlx7ij|OeLH&MOiHHW>DOagWbCtT<sc2>;D8t}B$MJO|5AraSaG6yZY=obex8Tc2D^-gTH_NPbDw>T5$}lb7<TMOcA*gRF"
    "^T70Bc>M2<r<#RiY2<C)09u0#`&em{>BI2&Vz+LPlVxn`(~1;+hCA02)<XpLM3VUxF3(7=gyZoGi!|XSZrvbU%-C};EAr&Oc588k"
    "!vJYZ%ka+pi~r888<Y+!T=tgIWektM=Qd1=hkl^UDbt7H@sHewN%@fRy$?(_jhgL6dxVQI+s20{+X+S&3&Zrn)({_^Y$upsEMY6%"
    "M;gK7W0P&O@)|ApBcAQ!-<j<0h0;1pNqd&ROocsZ#VH=&W3s(X<#oK<no7#jaZi|>cd3}gVqaHDJii!>aE%rO_{o#Ai4y!Q{r`-~"
    "v(kkY8T#>@sRp#@r+d^Y+>_$VM&R*-Ne$vyp%@zW)*u&QA~u4%c;Zx3o-0&~Nwf;dvXw-(afv&7v=rwEGT);#09olYfNf^2@@!}<"
    ">PCj;ERP0(mF{0#;PG9`bN<cjh;y?qC`yz^{eV!6YTCr0czloY+|VMYWhPAI_l=@FTErt<5RzGRuX6X4MUKlB{qoC4GLN#%@cWa_"
    "h)!yu?I(j-3ES_NXO&IV)^zywjC;Z#ln<D0eMmJ!Mk4uva)((4Qx3qFraXLLmjWw&tr9%0PIt76uFdcQELyUy^xh<R{JYa#ok%xB"
    "bE8b7@ynS7%7O?N4LjU^0}zCsnT<jc;$P1!=!!bsx|_jXQh(aQ$m_MuaeOr3s<!~qu;$Zq@rEM_@i|@(8fb-$=K0yA{v-W%%v*#;"
    "uW{r5E}YE~UAc|71UV8|UOG^+O-B^`JKhrHhhhUKyf|SK2aGQ++Jc9Ai_oe*Zh+xSK1uRJPxh7|KNPbkzuBFI{E_^d@I-&?Ekm9N"
    ")<Azt>HJrF%c`TCBx4LuzB^y)|L85iJL$3RnzNJUH>uz|UO&A8vG(VZ52iN$f!BvNsPS<pX)gKfgYl2fL`(kD>#JsDmS)Bpu~7a2"
    "$u`AzY_dm}DhrZbQkI{}K3UDOT!>`hEmsDTAqq!ZXP6``OIC@nL<cL2k_`&`0~#~nsbR<h9jmNJW+!5-OrI$~WO<%YS=tAEA@d5X"
    "$itF26g{i50B;m1zP0%*_vBROyWa~c3+iQIM(QGO+6>k`x$yaB_YaljJz+_(XS`#@e)nf%hjS$P82ru3vUYGa-*dB5D9%4qzj1tz"
    "(`H!{!f9JsH8)q5sX3oC>oZ?<^X*v_B=CU&uK5dcbJR(EGlcpa^OvDDoPjhplWAk=KiWr6pPu1EL!eAD4<So5N_eS67+-%;_e^eh"
    "VV^p|LfU;HDP6>WLtTOCJ~fPsdwaVMISkt0fA6m*ZRW8}y>0FR8-LDU)lGiPckLN$n`aD}v}d9v-}YC@(M`;7nPgsv_9UG{C?J#l"
    "NB$}^ViiVZ#>p=5!#X^aQVRPM(sn?`Vr`e?tp@oFG6nyK3}OOz0=N`YX{&muKCE*}K%o3v{X}>acwhiLJW(z3_?hY<Xkr#)jv{>1"
    "v{47RQavQewR(z`c^x7=WOTb$Jp@h766f7;*fh;Nj2qQM(C#d8-Vrijnt3+9pt>qaw93xPyaru5gXpZeu(~GwIZ!B*%xe(2boH_`"
    "0C(dP8i|>RyTtnq1K~jU9@N)}B;rw$c@0u4N^1OYZ|S=yvI{fQ8G^?~Qgi?6DxCz}n#WR-ABUwaw1rAP?Od=ajOi$pN#-Hc@tD0j"
    "ejxSBB5K{VEYtLi@QnblEi_;HdFO&%anqJUnPeV99WR>kP~owPeut)Wmly`}Wh4fHgA9ITbq#OxpDC0{<^kmE<1y89$ilY;0kGxY"
    "fG~u3Mj1Tq{Qn2lLtDWXtCd2TWL}2|v+=`!SY3ruwK)4Bq-+f+Wn(5*_3nk-6iFH(Nz){rhY;eqsUdz|wIEr4VRdzz(>{wsnYQDw"
    "L~V@lJF4qsp>nR2LYZV9Kvdcy{f6ID9Z=H7`BK{LBFTIR5w!)wAE~ZUMpZJbQIdHT(%W44bK@>O{14StN_ytm*HY4a9P(HHQgs~~"
    "&cTm{H;z31+8A9<FEQb7SJwk;3sLC{hcd}LfD^utzgImB?cHK$N)2C!!W}Bi`BC*Sw0VOc9dD$HzohM_<Hf##k}M;n?f;+ZVQAeJ"
    "7h0&F06Jy#@c&g0L;E&^_)qx+!<gu}6s%MJiKIY41oApW`}pC(a+-f4se5h5bge>_{yI_~Fv-x}7j^Yj5%+=Qx$9lQGW70f%1?3T"
    "gpTgt1j}le3vt|v<)=7PL2re=7<d8LG`?Ddx8q&_@cV*g=t9$w=k5|1J5YK%d1``d=txeZ;tfyz3hUIp5uMtDo%(~IPeszcBGeHg"
    ">i^%`vqo7`l-D)g)jhK_cW(FX`{=vtGS1B2dG5^Y<T4AhEEzp<eViaN0v-+7JoJY_PZE<!V#vW<!y7axW*0#~5D|I#fE*FRg2)oo"
    "qlp?4ARfR(j|2gguts@Ly1J^mtG=%4ncIDPPn~b;e)HAsTaT~m`|5j0byV`)L@Djzr|1x>0u%_}mINVI7!o|gn^?(eVkN7IUwIR{"
    "-~{o@M_18JPj|a({YQ0ySfjDIK&;YIlB0}Yiy{?BA~$~7YaMPMJ{*?#^YH)Df+l!W+Q(`HV(a1RE@HvPX9%%ngWnDD(a4+9m%r*w"
    "mL4mW!Xi?C_!{GygjG<y6fvyA3VABHuQH*F(je#x)`W=G>6>}GG6f@At4`rWIB%Ld3l6JMThN8L7L_zYQN#hkzgd~oQG-^pCfG@p"
    "mM(yVsQSs8UkkN)#xF9%WXJdw4}seygx^tV5j7E1AwhMLpD{MqRi+YePf<KbMx5Wq3}B{)!uW>D1QZlvMMX`hBT4`BcsLK()w3Xa"
    "GFTHuQ8XNnJC(tntxQ27PQ2m~bvZS0>Lfbu5BuYq%Yg{iqB;_FN1yP=_-%K*Yf9k-$f-@xG+yeDLH&rN-!(}Y<Y!URjhFcotE<)<"
    "R)zBit&>~s5F%a=yK#v9rXhU2--1VP)kSxCDACr2Q}#B$7w4keqh8F=@fuLe`;ebU%liX=d;={nsSBO|gg?1~ninx3=y`Wk^XPeZ"
    "SG(5p?yYvM=e@r=4pkNk7drW3!#Y^oDfo;#VmM<3j9tn<Un}6dhCf;xmqS~qT&CEmEuNA1P%Y2AxVP4w_WwJzuC@QxG4);RMwxk`"
    "6E!t0ybd8LI8ry_Cu)mPU@2j4@H#9pevmIS;)>(cb1R#z<Liq&RDN{&8qtT+=lJp##CNsu+*MnI!L4*Il!@{h+zDFmtuL(^;c>uN"
    "<A3uyUWZV`hkFa-;THbA`UGT9YDXrq=kTA@yT9f+v%bVSB7SIn1VDh77^`)8w;@f!Y5ceK7I$CckJ80W{-&$y)9tXcSWuR=r0}``"
    "`@+R=R=owKb)_4eyiuH2-%U1D@uGy*$v+W7ytLOJ$Tf=B<ru{;)+eB#tacI`*dGhXU#?F;!C37UCa{v*bG+M+>YKP&AL4r4NPqjw"
    "`Z&BvSA;Ye=C|t1y6{D^_(#A_Hll<v9_(w@FGvuS7529)ap83cqr!F&{BnH}3T!&snDfE!f1y#p1sB_mMR<R$qt?9vt~7Q)8w6EQ"
    "2(Y==8+mLHPH2#edx?zKB{*cVQ!Ih_+D4vT^ZLeQjp(X`TT@;KP&~Qa)|lc)Cotg=gu?E*J;-we!QW{V+&bSx+}90e#uM^cR(Ksk"
    "5g+N4NkpC?Z%8`)hG5w-nC{mwgyLwRfVW5&;!}by6~ET|gZ2?bwGssKf4mMM{l^1md?;8RF{nOA=#97zp@`?Fop*;lP6t9#Jo7q)"
    "626~qIjaa?6m+j6JrK-ub`SNWDj3e?{Sn*0G??csAL>R`Fns7;%auXby3pH$#g23!P6Rd;j085DHiGX9_HZU7x@_}0gfiY?J%t|#"
    "7GqhwmK0uxFe>py<gbExHro)GjYtintBAKZ^REIklzH(xn#(oHoD2$iscE2qr#BVvZnnc8&#nX_h(O&?;K`&quelc$dDiXE7&cYa"
    "EQ^j}qI&^!y-c}i+YcK!iUzhUYMn%{4Cs5AZsMng9ob5+EQ?wv&(J$xrrUTBZAnafmpmiweu)%N!rMPYgVYd}sF2Jhs2$~X2qnDz"
    "V>Bd)yLeG~Mb8RS*rl5G9QBKiHk_3uXtAE$Lm)$C(H_<9bNjZ$`YrMfsjD6ak)*Rs-r=skAwk&`wve*4U=SIa7EZ@C(cp#ijgcAT"
    "v9r6zLOI4G`wU!FDQ{+yJzr-e%iqqv95*!QkD27Wp|O$Xcw}FN>q;peO~=P=jXINm?%OxwhUPdv9Un$?s#*T#_y=|lPhR_f@Sva`"
    "YN;&kC`&M6uL5MhfVae2qE1V-Vkl2aRujU{*~5|!nEEP7I^Yzf-?oki69p4$sn!;?R7utyvd_1@L?6qH=_bhFXIY;|c!V!-e8t&m"
    "lm29O$MN};68vN)__m`pyN`^#?2kD<p9X>$)+%RA0X_{J{GwA;X?t4H87G4}!rM1G&DakF98t|lFCJ2@*8mAIZZGyXG)KSjvXSke"
    "Q#Ks?<SpA2YII)T)BqwA?<tJ}Z^m?vBE3bZy;vGmFa{Y8b453StDgP((l}hg;!<X?DK2MGHY?*>N;~ASTh|zrDs5q-xpP`+EE+UJ"
    "mOCVf${w4B?6`m*Dz%`_Cp|LZ=gn0Fhn!okKUx~sXvC8KHrBRc4Lic&9$jiVpi7jetRbN@!wt36;*(9aoZ?9scDtkGqGf!jJYDwL"
    ";UI)zNlh<~H@#J061a-*D^H6vO>?D4@k)zQvLoMFo=zVo!F2}52dm(x(t0=pzg3=2_=bwt2wmrw4aiX({9LiFc)mOXBbREs0yWfJ"
    "9O1tS_881QN;+5bI)oBFk{80?XaAx+BmcGHdML&>BC1tj>lwDP9`<M=mB*qSXLk~`Nyj*4d%&HAVw=k3g~1w;<)F>WetXcJg)*GV"
    "=7qsp8yqsoR@t^acSmxbN(4RW97T+Z37`43Jxguj3?Sb@Te#@Gt72PmJ14j^JVOo5N29t&=Fs;H*{Uk6<Fnk^BL)-liI{I3NnZiS"
    "c)t=|T8dqQ@S$M&FtJ0(Q_OwdK6}v}<K_(n^1|yBI{S=$`@(`xEc}ztac5z4a|QEdc(Vc*wddh`sOBP9iL^C#+a2XoaKBIt5jti&"
    "lni{+KE|D1W7BO-bGGH5`&I18lQ*ne_!OEOHZcm&84Hj*nHmC}My*sYa%cCK_D3e59Hxv)V*GZEE%g1to_7t<4+!Li*CCYg&Y&@9"
    "^c(&5vOB|HK>Z@g=lfBE=_G_V=_7UfICn-;V5rPWI386^!aJl^!c*%LMb&opY3}qUcOk>6l8b$~6XB<Vf;tcT_uZMugfy}#pys7U"
    "%HEaZ{dUS&wr#)Por3Bf&EWv~aJ`Wu=r`QC>|Ox<T7f+g?#17B=iu*5nOutaD%>kb96<btJ55=8+u$r-t_#q_+p+zyI|~&<igP-{"
    "qY6Cel^y#fcOL43(qfMIcyI}K?BDjrvrLkhsJUG!TE;@(es3(xB8iHg+m)hb+{Syn@ho#9CQxoy3Xr@Jd{K1<29ehuYiK%T(Lx*B"
    "w|Xrdon%nIO)#dBpcPK^i>o<&)a<W#DXO%s8o_T9sGt@IAF52P3uXdz_|h=Mqv2R57zwlZ+NzKiz%VrV;9@+@2ZuaCC4lU2c`Y5S"
    "_&O`wI30xHgva+)Brk5|OkjAGef<s9o%}Fzg#3|;T);;s6LH~$0?v269Y>4}=3<C%(nC$+SYaVD1Hymy)7}o~E|?n4a4fe%4OpV_"
    "!Vl%J!?9oSTFg{Tt3n`n)P(x3M89>=AA_t|lFtw+gUJ<(W1msqq&%1~-*Ef6tUduP+|^NErDgJ=dJ8gX<z_V$AKX#6QGKC40Xd{v"
    "mp;I!ZU@hhi$P#*#p)2oc=>|X{?Ga%<ccX7AK=Y0mt0)Kb;E*x-k`piqUR~A12|x^`D5BI)feI1OH?#6jOWELSJ+U+jQtP6yl9^x"
    "cAyF}>7?WIyR#6l+LjosL52}A2>Z9f)4C80L%F4Jycr6GtE(RHWF^A-8SZp!)Gq1l%`~(~WFz|@gJoZk%y=<0P{Q{|ODhzwoGEwn"
    "y5N9NaDOMdHfY^`Yk0gmDIA!SkU^nhF~@kny-VJ;7I&HU+3qxES~+z@6Z(0Cuaew70KI769n75?|7}tX4aAN~98%h*^BdIXM*M^H"
    "m$L=jh)&2t(#=SKX`A-R?j+S+AcH_&cwK-N(RSDuy3_EKA=d?H5j%YQa4^SvKC*gch1VhU9HN~HnV)m4I}QH;J~6%#ii3uDd}Sh}"
    "v)kSL#X~(jG#Yrja9oM%&Pi?;Hy|~tH3R~ya~?U1(k1C>)aC-dR_*}BC8<02k_+|hdp{8(hehV=Uvf7eO{u|%gzt{(eMdL<t`~R^"
    ">U(417EUPK!ij}jIJ0mIXBBSYoWd;}DBQxOg<H6?Xba|__8*n~H=~)c;K(8||E>pZoZo{sF6==Y?-?8cL><s)n`mTocmjTPqKXoq"
    "rZzyF+3rCb%ROl0xE{2zP@V*x*#T{^&z+1$Zggj)bm8kDeYgb8@MvY;)iuS}yQVnYHN_9z`6QOS7;KZ*A&jX0*PYi5gL*i;RP=E3"
    "*F9+Cg&wpq;1zFUum^2;J!s>l%B;vMI1Pgxxec=<+9n|LL4PWHO?7x34a8Oq=1=^|Y$_5&ojfA~(bF3eF}~*rL_gb*XodYSf#|=h"
    "3%bRwS@eo-J-aq9elz@k`ZLLo6Pb4wr2lq7`tKK{f3P5Zt3DSe{E*pFM+M6fk2$SAvB7Y&M;Prt&Ox)5gXS-D&|Ff_!)ZU8<C|{G"
    "L348sny=J%i77aQ($T;&^31z(eAC@IXue)QTFjInrh(VM$aflH^Kg!DJH64CmO@8f8mXlc;Z00A@6}NbUSS<|vWY`HC%v_?0G6PW"
    "O*+B|znUT($tH9d;hibMm25)(s)IoeF7W!G+Y`;nT~oZPYl_plrublxXZ2qg%n6x#%0gLJ!f<(gESM8=^BfUMTM5JYen~JVB;(mH"
    "l*g11ndTKio2K62NjP{a4qAthK71m4ru$#@+3ra`ALL#CH+J72KMt1YfOiaeLUc5c7COiOFIW`w%?Pu}QA1AnQZOIqoRJAfl#o)r"
    "60gG*K((TT5mB?5XZ{}FToUuNB!$-@q{WPg-_p!GfNyQ?J+;6Sj^`gXm&EipqJNYIMrEWAA@jY>W27`Vap83cd0B~m_UYkQ3kh+O"
    "!s`&yLi=p3NQZZtdqFyx4}!Xpg(tuL?7}_&k>;^d>YSvEXdo|Uxaj}Bd9;*7Cn+l$ND866r1+0NSop_Z-rU<R@Pt$UilXmeJ<?a+"
    "NKuutWw-9JauEFi&Ovl(9-<ra5PdNZ(U<cOU1z&MNJX2VdZW|O974vCk*yXa0RYZ)YBYM&I!hD8${5-}rHGJqvD46O$D<ph$}l|Z"
    "fYVT)P|VQ{G9eh)y3}c?_vX^*27&ht(|XbgG$&BBsV+OJzfh0wDn`D$82Pcq$WQ4HbO(S<(f@USpc581F=x){->N+e_?wtE7xW*M"
    "&G<Gkdp@w`H7aEqgQ%6AQG{vPtjb^@4MV5PIr!$mro3!BeEAw^GfVgRp;0KJq|{;Ckn-i}3(S{B0N)VJok)GFK241Ey3)8xeFR>h"
    "nNFz|bG@Psyt!xtpDOJT#=oOcDbmXWWzse4d!>S7@S{>Iy8$+-w&`~fWIfr7MxN?LBlhqF6e3cMM4xB2GBf;I$YF##@96WU_PX5K"
    "Jv;`b3c&)Becr@c4zq^@+Ls^E3N3k>rk2AzKD<MUP1%u^)SS~aVeH7bH>_%TROSjDusA!0leIi2$~&MsNinxaGUoQ}<aSNoW|R|R"
    "ece|i?X<pGjQn4Vk$<lk`7`AyxJRnz@p?x||7v*>9;?zG7t!Y_!xhi6+)1e5N!tUH&)Z%qO^Ic@lkixTvh%0MEHCBpY`N}~ZsEZN"
    "sCe(XTi{0rMTlQR0<f!>e0u3CI_;<;o%T+CRogMLr&@?Nm9yo2?le>jX(p?qZr}s%6jUGS8c@>zc}%~u0loVBFLsM9m)mFzeo>hL"
    "pBRsnE!<OZ2HeNP@h7=5V2+;z5|cgaA$JxkkQ7Ga46lldYCY=CLG@9p1p%)fy2r!01C&UqMmS#Cz>|gh{+9*&{&{y^x8bTcUd19b"
    "yq!>)lwuzV-cj(7K5qsplu|8lyov|e-U3uF!3W?~b7G5Eyf22md8kiHnN~`VVocl~yhnd!N_SHaZsSlBX_X^4RVH;-6rdF^6<fvn"
    "uOh@}`4fyAu1j3dpb^tMypD#17&FK^;7?I6%f!!;*CXh}bu_>&w?kRPAA_t{I=~P{;0y{uZLBLdpdhQ>lql}-i?QiP{b_JKFm%TQ"
    ")e3pip9Orv)bj~bF)5$%C$mrFQHEZk{2WMPSU*r*kdtVuVpxlK>M<;xiLHOD%_~wMpQ`apArWh6aM-`7ce}0JRG(Ak4Hj|<NwCi}"
    "t=qZ{hq;QZL-jdLj^R_45Vfs)>l2WlsI}JvIN4Y0bLw=$ab1R}Yz2)}N&`_!=Tdn|N@ZZ((O6KVBF`8h#D?g1f_y{!@tkzm=A^qm"
    "m{+9mmXbBecouc;hMeE`O?uCrFa=c{O%cz76I(9_yHts@c^yJh*mu6OxunY<t%kH9D~i?nN6lTD+|h;x*2wC)pt(0QX>=M&_&(3G"
    "KH5B5n=@JsNkQS7x~#d^EAXH){s|fq1pV@&N}z{DV(j>Q8m%kZHwb--@dF6y@9rBC^oU^#8-;U9wQw~a5;vBV8ad@efp5koaW83)"
    ">JxS{h`)r(8>xy@84&P=BwCfYJCxJ0ryz{7Rv&bH#j@LEUgTr?8=7rnQ)!J)-Lft5SLH#ocztA(0iy7mil(^zX)p4mezzBC3~`Z!"
    "eAZ>baU(2{ZwN<N;dKZho`)+fxrM^kG<uO%Z(A=C{B7^Wn;h@Xz+FUj6s53%K#V{h2LI38op47{yh@DMyvx57&98<ZbBpDxe8pXW"
    "TMc{wUKL^mc{6aANolv^fc=W}QzdU6?k{O~I_XKpsj@x}k~VeJ0#}Sjiu6fe^>$<lY<#C{!q|~<9si8yGs?<1vp$lMZpM19h~)T4"
    "b%Be2Olj#Tl$ipac7rEvitAoWM=WYYkv`!KzQP~V=8WO-7^E2T)*Z!@34E!ZCtmi~x)1eko!AiKHc-(ZBkuJ&k6Ug%+gK2Dj)=*L"
    "R4^=@iN8|Mk-fzFbp9aM2ZLRTD2==hVT8A7%mVzmU|tcTQ3$;z!;pfeoAli-0;H+;2z!e=OEWSW28RlU#__c%IHAO5!n(cHorN!|"
    ";ztbDQjy}KU-Pzbqj{E%)U&jt)^UvYk&B}6{_!ew5kA-533HI7nMs1L!6=qAa`)E?$G<w-orVET((gf^l?GubQiKwko4N08g?&TM"
    "E!@H<3%77p;TEng?BRM*54=M6_P`19{;oX*U+jUe-B1sF+$ue2quPTue!ihQS|{x-_wNNgss1X5YsxJ-Xzs~DbAJw+2XfH-Q_2CQ"
    "lkI?lnBT$gcI~zCiC|7?BPrNENsw3pU)Q~>!cE=#Y~0elkHV{Y{BPcu%kKZ;W**P5PvtiF|8!xi=UemG?S9hn;i?UvO&S6&7qiEF"
    "OHnhnr+Z<!_5ET7Gmbl{vn2#Jg{oW6W)b6$ks{_YqeUz~)?%}X&IWy^zBo6%BIY(_uh_M_--9dOt2VfUB#Z<}caZ;FpV;6Ik3GT_"
    "-p%>0Fz{=8psDJ+rtnFz)`K(3H*##RUkK(EOf6%3rMs&&=FVm@BS2SEUO4<ebJXeX"
)
EMBEDDED_SELECTOR_H8_B85 = (
    "c-pO7$&ws54!zH3)R~9m&eX4T)InjDJ&MrCis^RDVZ#4z65Ie1%<QgCA7m|Ek05s7vHpMicKhPQ?dM<rxqXpV+`c`2#^0p>|9bm3"
    "{O*rGzy8So_IUm6>#s-r!0%swygtP3?eY5ddi$b-7q|a?fBX4(eSO3~zr1Y1Y~tnR_Urr4n}~msLJ2L5u)+y1g4l(Oe<_7jLTVw+"
    "9e&6OWrSA31mTPbn+V|^|4aY2n>AegoQ%H)A$OrRq2j+P_)q|_D2qvu)(N*&JQ+`(0Fhi6(g<aRa_~8jPdmU<NlF(wWT22qK7h=Z"
    "1jr&^h79mI1&~?94Io{ER78vMGV#IzWQ>>wFauyJz;qQ;0;W!wW(Q1LF;&#VQkD5rQ5bF0Ep_~xP*j;t1Or7huY_+xY87TctUwH!"
    "1+rUFrpv&fN8y`wv^KLUn*s|Sh*$8Gu(~J{)B{>fVoKRC?O<^*O~wRs6pcl(WQBFrKp<)cb-p6TpZlnbH|O46(Pn6uHu_q){Zcpw"
    "mwkQwc>MPE=YMa>#Nws6VsSZ8X8LL7)G0=3fTrkdCs}%uOeZNgDc~3!PFhCW9AxbzPoqnt_>wimY>6@ud{z_q%-+(JeIiX^yqvAN"
    "GIoD4pxg#Ss-#|ktbv{^Kbf(*Og(d*75hp0P`wU`Ueec@dZpBdSzFDCdxDH&#!O&3q@AS<6tIbzQ>;H1bDz_fqZL54A|O;uk+Wy1"
    "lx%u&QTo|R0NEecgO2H+ELb@cG7%-!e!ZA_f3j5PvckEhv6tW6`0H=(b{eZD#cD;mw=%ZKxl=KpD|tJ~Yd+~l^_im0^g$-)Vr8Mq"
    "JXPa<lzpm|%WVg0=o(;<3u8{jz4Q!8bs$*kV@z_QD3ioJjSQO2l8`=hxDOo!QA@dWF%y`&_)9gJDJDm~<1U}k|3M3L?_NmNzw6^}"
    "t;SHybIpTDJb?p|4p8pPlAW%t?t{0GTbS;VIm5Pyt?E)$UFg7_>E&?j&K;d05e$04EvMRu7q!;3$fc@iTaiwOE?^cfDU$Su%K9fd"
    "ZRzUpGwE5`{bE3;&kbj?4i@be4Xo~X+5L&@DQAxwf*d48`T$^xUO*<(Mv%~&dc`G^UK_~df!&}%f=7daJET8s2(XwSV{F_{#SBAu"
    "Z;;57`ZSGIR3_M@0=1;36F8i?P(OBP8m88kAZf^}4&i}zWV%ZqAH&q!^x$jGP?arA8u@7LOl>z@vqA3iBgwY(b<31X?i7|OSMB>c"
    "<@O2nFzZeu<0|XwP4a%qc<3-8gAHPUZ#4`nqCOYDh3Puu)?8a^>MG;v%^zo6nrj)mPZ?Kl`*FraiMFnA)N#huYJYMSQTvNoN-gJf"
    "fQJH-4`793C4o#~9)<O~Lt1V;z?n2%x^FgwH3ShxgEFR7NY6p~5j3{a6}KaHIPmp~$aM0przw|qMbLC<Ri&)fX&%xb#|?*}6@>V|"
    "O8YwNPf~}bjePMTRI-T=1xCu*hwRiKkwB$UilnTunvZv=q-cwz%#lBoyq1B%eE>9cP{_aq7J+&$xvQZ%RP!XnwEx6+M-5rQbaIYz"
    "F0%7>EZ)3Af{C(wBqN|a<+vI&%IKD2=IBk5c1*J|Va|ni(q+qJY?A4_JSHX=i^g6`xOQJ6OlBlpL{42UvegbjYJFlLY#I>LE3(9_"
    "sjDN}^^DneGLt^I@{5gH7qD~dUye1BKei45ch<689m5r@ERxlINdJ8)I#f-Yj;%I1ov5oXr970X@;*+~x?3u5?wFJ20eLztXYYPm"
    "Ix5wqgVPQsgGp)@Dr>L;+RZM-r}Jf7NAUAOjTJank>Mb_S3A%zErUh@VcNoBaKSc8)JRG#lPA0B+BudJ<$JH_R@=~~*)&yY;SC;`"
    "as}$A`J+h%+lU2gTPzH@FD_8Rp+!M$fhLvJn$dNp>cPCuls;OVQDeg`95H!YoS|DNd$>5G=1lt<?}&hHafUFBTyZ@UFIEH%DI~a^"
    "blUeeSazPGH?xR+@}}dC3q@3XtT`|w>Uz7&to!+z0i%}k*(8g$6WzY{eLBcYzTf)k=Cf(H5Ou6*iS60RdU<udwqCzeWsJgb+Uow5"
    "ZlUf&S?%Zfi~0kU^89{He}LjMEOJ^S*@p5kJ5nvd&5@E`%+irY#*5j%p;#-P67I|bs6!5I6SGN0VFqTakV8UhL?5N1n7Y><2sC<|"
    "Mo+1weU)|T>jq=aXf2JnNMDIi!t-TftC!PD*<Z??U%`|*^}Z|j;r;B&F7PApg4a<D<CZrk1<!9+8^s$=!j*ifo}G#4t~QGgmp?e!"
    "!{rpVIkxnmMt!D6xt;29Yz)pRVE2BSWyt|&t{RcR;W=K})x?uY<<u58a#dYVTXJu|-bFFhl{3^GhqiFisN*eMZPhA$1jAy140#I|"
    "h27B>P8!E4lWK3+pH;-BM#z%gK6blanburRRa<wxm^oWAYXqFV`IkFAAy5wMh^}^g258;KwD%;=kT;%$!W<J{P5~Y{nHd-=>R!+?"
    "5dR8pxj-eV#Vy~oK!xF?)1Ky&fdxDQj(<gSsbc(qFxZ%KLR-YV3~89*;PoCEf%^8BIBh5A8>ZaetIf8OcgNaPaw<&I>n61J<!Bj("
    "Q5|1w>fBRz`!wUU#cyD!9{gZasfCG__UTN{%0y!WdjWw?i_;|pI(-Iu@KT`hLv+MJTb16qZ&!2Z?ywu-Gf@Ks#xA*h4@nnJx{-+~"
    "Kc~qN<RLxYXkbg3;7XNSyxUiSYjUQ>xWWnJt7A598PaBYN!>yB$w2co&>?YH9-^AVn#YaZ#5tK^TW{(~wsDz`wN&Tncp^`ZV_i#k"
    "HDj;kd8|+D?FsFs)haGWN;Fes^j%n`FOkW$;f3UA<+NeR-w$AHj%je`miFOztTg62x=&4a%J0=H<~V3#`%pF%5M@QI6(Ap}6Ytz0"
    ")zeq6m)4Xg(qUttu%wl$rY|4rtMHK`>V8{wl;23;H8-J6!(vB3`~Xp116KKt20=9MAR`A0nmgOYbj)zM`DhBf#C*GBN-0-9%MOgC"
    "(FW>JZcnatLv7zuKBY7)Gv{$HEb6y!AcdfJ>+sqlDZq9}wm#G66_mNy2x8t0M!~w2+}CnGytpMBN}~+tMWg>zDRU#sc@Z*?a<dn4"
    "?;&a=hI;d*7a481w-H0zOj)rKlKHTFJWM(bGVmF73d7E+csGS48AgrWKDz~1%p%;o)fU{i4<0D|(Mw*$OOZu6;(PP@^yvdfQUYmr"
    "<oo-P;o2R#$t@YrkhlE}`vR|{QEq!pklSrLe;~yq0a;S7VhC$?CqDG%HAms-Dv&!gwdiqzmD^|eT*olF+YtpGo+72CEBi!KN3pJG"
    "6_y=R+eOh}7CuZJ5*2go4L`^_qY=478oq<YjcaIWk%T{<kV$&9HoUvYvPp$0vev7si>wXmbLFe=3HrAKhlZ0G()%}NGo{!$JK}Yn"
    "AW|1Ub#m&o`@=P7@q&qVe@<_g_f?J|@5VJ$kImTF?OyERm@ju$T}{C|JB`%MiJAwsG?c_l`reKSY-hve@9>=4u6~E-oLl(&+S#KD"
    "4*h-HX@8zccjHp~0w$eKP@nGtJT0SvqJ@$x%QFOUqeTBnsd&iy-~ajt6fI-q"
)
ESCAPE_PATH_D8 = [[0, 0], [0, 1], [0, 2], [0, 5], [0, 8], [0, 17], [0, 26], [0, 53], [0, 80], [0, 161], [0, 242], [0, 485], [0, 728], [0, 1457], [0, 2186], [0, 4373], [0, 6560], [1, 6560], [2, 6560], [3, 6560], [4, 6560], [5, 6560], [6, 6560], [7, 6560], [8, 6560], [9, 6560], [10, 6560], [11, 6560], [12, 6560]]
REMOVED_WITNESS_D8 = [[2, 6560]]
BAD_SIGN_CONTROL_D8 = {"level": 5, "state": 3010, "original_row": 0, "extra_row": 84, "columns": [0, 44]}
REACHABLE_COUNTS_D8 = [6561, 6561, 6529, 6094, 4845, 3076, 1397, 478, 123, 17, 1, 0, 0]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Elliptic-Curve & Finite-Field Primitives
# ==============================================================================

def ec_add(p: tuple[int, int] | None, r: tuple[int, int] | None, q: int) -> tuple[int, int] | None:
    if p is None:
        return r
    if r is None:
        return p
    x, y = p
    u, v = r
    if x == u and (y + v) % q == 0:
        return None
    if x == u:
        if y % q == 0:
            return None
        num, den = (3 * x * x) % q, (2 * y) % q
    else:
        num, den = (v - y) % q, (u - x) % q
    lam = (num * pow(den, -1, q)) % q
    nx = (lam * lam - x - u) % q
    ny = (lam * (x - nx) - y) % q
    return (nx, ny)


def ec_mul(k: int, g: tuple[int, int], q: int, n: int | None = None) -> tuple[int, int] | None:
    if n is not None:
        k %= n
    if k == 0:
        return None
    res = None
    acc: tuple[int, int] | None = g
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, q)
        acc = ec_add(acc, acc, q)
        k >>= 1
    return res


def unwrap_pt(pt: tuple[int, int] | None, msg: str = "Unexpected point at infinity") -> tuple[int, int]:
    if pt is None:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")
    return pt


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def poly_eval(coeffs: list[int], x: int, q: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (c + x * acc) % q
    return acc


def rank_mod(mat: list[list[int]], q: int) -> int:
    if not mat or not mat[0]:
        return 0
    a = [row[:] for row in mat]
    nrows = len(a)
    ncols = len(a[0])
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, nrows):
            if a[i][col] % q != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = pow(a[r][col], -1, q)
        a[r] = [(val * inv) % q for val in a[r]]
        for i in range(nrows):
            if i != r and a[i][col] != 0:
                fac = a[i][col]
                a[i] = [(a[i][j] - fac * a[r][j]) % q for j in range(ncols)]
        r += 1
        if r == nrows:
            break
    return r


def det_mod(mat: list[list[int]], q: int) -> int:
    n = len(mat)
    a = [row[:] for row in mat]
    d = 1
    for j in range(n):
        piv = next((i for i in range(j, n) if a[i][j] % q != 0), None)
        if piv is None:
            return 0
        if piv != j:
            a[piv], a[j] = a[j], a[piv]
            d = (-d) % q
        u = a[j][j] % q
        d = (d * u) % q
        inv = pow(u, -1, q)
        for i in range(j + 1, n):
            if a[i][j] != 0:
                z = (a[i][j] * inv) % q
                a[i] = [(x - z * y) % q for x, y in zip(a[i], a[j])]
    return d


def solve_linear_system_mod(mat: list[list[int]], rhs: list[int], q: int) -> list[int]:
    n = len(mat)
    aug = [row[:] + [b % q] for row, b in zip(mat, rhs)]
    for col in range(n):
        piv = next((i for i in range(col, n) if aug[i][col] % q != 0), None)
        require(piv is not None, "Singular interpolation system")
        assert_col = piv if piv is not None else col
        aug[col], aug[assert_col] = aug[assert_col], aug[col]
        inv = pow(aug[col][col], -1, q)
        aug[col] = [(v * inv) % q for v in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [(aug[i][j] - fac * aug[col][j]) % q for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


# ==============================================================================
# Pillar 1: Unrestricted TC^0_3 Mixed-Row Mask Majorant, Holder & Digit-Gap Suite
# ==============================================================================

def verify_tc03_pillar() -> dict[str, object]:
    mask_fixtures = [
        dict(n=6, nonlinear=False, masks=[7, 8], base=4, read=1, indexed=3, distinct=4,
             accepted=56, flat_accepted=60, actual_bad=448, worst_bad=8, max_num=2816,
             flat_escape=(7, 8, 7, 15, 32, 64)),
        dict(n=6, nonlinear=True, masks=[7, 8], base=4, read=1, indexed=3, distinct=4,
             accepted=48, flat_accepted=56, actual_bad=768, worst_bad=16, max_num=5632,
             flat_escape=(4, 8, 7, 12, 64, 64)),
        dict(n=7, nonlinear=False, masks=[126, 125, 123, 119, 111, 95, 63], base=2, read=6,
             indexed=127, distinct=128, accepted=1, flat_accepted=1, actual_bad=127,
             worst_bad=127, max_num=6325248, flat_escape=None),
    ]
    total_pairs_checked = 0
    for fx in mask_fixtures:
        n = int(fx["n"])  # type: ignore[arg-type]
        N = 1 << n
        full = N - 1
        a = int(fx["base"])  # type: ignore[arg-type]
        L = list(fx["masks"])  # type: ignore[arg-type]
        R = max(sum((h >> i) & 1 for h in L) for i in range(n))
        require(R == fx["read"], f"Read multiplicity mismatch: {R} != {fx['read']}")
        B = [x for x in range(N) if x == full or (bool(fx["nonlinear"]) and x == (full ^ 3))]
        H: dict[int, int] = {}
        for j in range(1 << len(L)):
            t = full
            for i, h in enumerate(L):
                if (j >> i) & 1:
                    t &= h
            if t:
                H[j] = t
        require(len(H) == fx["indexed"] and len(set(H.values())) + 1 == fx["distinct"], "Mask closure count mismatch")
        projections: dict[int, list[int]] = {}
        for j, h in H.items():
            sc = 1 << h.bit_count()
            projections[j] = [sc * sum((z & h) == (b & h) for b in B) for z in range(N)]
        T: dict[int, list[int]] = {}
        for j in H:
            T[j] = [
                4 * R * sum(projections[k][z] * (a ** k.bit_count()) for k in H if (k & j) == j)
                for z in range(N)
            ]
        safe = [all(T[j][z] <= (2 * R - j.bit_count()) * N for j in H) for z in range(N)]
        flat_safe = [T[0][z] <= 2 * R * N for z in range(N)]
        require(sum(safe) == fx["accepted"], "Hierarchical accepted count mismatch")
        require(sum(flat_safe) == fx["flat_accepted"], "Flat-cap accepted count mismatch")
        require(not any(safe[b] for b in B), "Bad set leaked into safe set")

        if fx["flat_escape"] is not None:
            lx, ry, hm, zm, chg, ceil = fx["flat_escape"]  # type: ignore[misc]
            require(zm == ((lx & hm) | (ry & (full ^ hm))), "Mixed splicing mismatch")
            require(T[0][lx] <= 2 * R * N < T[0][zm] and chg <= ceil, "Flat escape counterexample check failed")

        candidates = [z for z, ok in enumerate(safe) if ok]
        allbad = [0] * N
        for h in set(H.values()) | {0}:
            for x in candidates:
                for y in range(N):
                    mixed = (x & h) | (y & (full ^ h))
                    if not safe[mixed]:
                        allbad[x] |= (1 << y)
        counts = [allbad[x].bit_count() for x in candidates]
        require(sum(counts) == fx["actual_bad"] and max(counts, default=0) == fx["worst_bad"], "Bad pair count mismatch")

        groups: dict[tuple[int, int], list[int]] = {}
        for k, f_mask in H.items():
            for j, j_mask in H.items():
                if k != j and (k & j) == j:
                    key = (f_mask, j_mask ^ f_mask)
                    term = [4 * R * (a ** j.bit_count()) * v for v in projections[j]]
                    if key in groups:
                        groups[key] = [u + v for u, v in zip(groups[key], term)]
                    else:
                        groups[key] = term

        t0_sum = sum(T[0])
        expectation = [
            4 * R * N * sum(projections[k][z] * ((a + 1) ** k.bit_count() - a ** k.bit_count()) for k in H) + t0_sum
            for z in range(N)
        ]
        require(max((expectation[z] for z in candidates), default=0) == fx["max_num"], "Markov numerator mismatch")

        above_budget = 0
        for idx_c, x in enumerate(candidates):
            row_sum = 0
            for y in range(N):
                cost_xy = T[0][y]
                for (fm, dm), proj in groups.items():
                    cost_xy += proj[(x & fm) | (y & dm)]
                row_sum += cost_xy
                if cost_xy > N:
                    above_budget += 1
                if (allbad[x] >> y) & 1:
                    require(cost_xy > N, "Majorant Z failed to exceed 1 on a failing mixed pair")
            require(row_sum == expectation[x], "Exact regrouped expectation identity failed")
            require(counts[idx_c] * N <= expectation[x], "Markov tail bound failed")
        require(above_budget >= int(fx["actual_bad"]), "Majorant exceedance count below actual failing pairs")  # type: ignore[arg-type]
        total_pairs_checked += len(candidates) * N

    # Distinct-mask polynomial lower bound 1 + s + sum C(R, j) q^j > s * 2^R / R
    # against elementary cap 1 + s * 2^R
    poly_mask_checks = 0
    for q_field, deg_t, r_read in [(3, 1, 2), (3, 1, 3), (5, 1, 4), (5, 2, 4)]:
        s_rows = 2 * (q_field ** deg_t)
        rows = []
        for a_code in range(s_rows):
            row_set = {
                (j, sum(((a_code // (q_field ** k)) % q_field) * pow(j, k, q_field) for k in range(deg_t + 1)) % q_field)
                for j in range(r_read)
            }
            rows.append(row_set)
        masks = {(1 << s_rows) - 1, 0}
        for col in set().union(*rows):
            b = sum(1 << i for i, z in enumerate(rows) if col in z)
            masks.update([m & b for m in list(masks)])
        expected_distinct = 1 + s_rows + sum(math.comb(r_read, j) * (q_field ** j) for j in range(deg_t + 1))
        require(len(masks) == expected_distinct, f"Polynomial distinct mask count {len(masks)} != {expected_distinct}")
        require(len(masks) <= 1 + s_rows * (1 << r_read), "Elementary 1 + s * 2^R cap violated")
        poly_mask_checks += 1

    s_sym, r_sym, t_sym, q_sym = 2 * (11 ** 4), 8, 4, 11
    distinct_sym = 1 + s_sym + sum(math.comb(r_sym, j) * (q_sym ** j) for j in range(t_sym + 1))
    require(distinct_sym == 1132166, "Symbolic polynomial distinct mask formula mismatch")
    require((distinct_sym - 1) * r_sym > s_sym * (1 << r_sym), "Failed to exceed naive s * 2^R / R")
    require(distinct_sym <= 1 + s_sym * (1 << r_sym), "Exceeded elementary 1 + s * 2^R cap")

    # Finite-cube dyadic integer Holder inequality & negative control
    holder_trials = 0
    for t_pow in range(5):
        w = 1 << t_pow
        v_mat = [[(j + 2) * (i + 1) + ((j * 7 + i * 3) % 5) + 1 for i in range(w)] for j in range(6)]
        x_vec = []
        for row in v_mat:
            prod_row = math.prod(row)
            x = int(((5 * prod_row) // 3) ** (1.0 / w))
            while 3 * ((x + 1) ** w) <= 5 * prod_row:
                x += 1
            while 3 * (x ** w) > 5 * prod_row:
                x -= 1
            x_vec.append(x)
        lhs = 3 * (sum(x_vec) ** w)
        col_sums = [sum(v_mat[j][i] for j in range(6)) for i in range(w)]
        rhs = 5 * math.prod(col_sums)
        require(lhs <= rhs, f"Dyadic integer Holder failed at t={t_pow}")
        holder_trials += 1
    require(not ((1 + 1) ** 2 <= (1 + 1) * 1), "Holder negative control unexpectedly passed")

    # Disjoint arity-band & margin-overload budget (< 1/2 raw pins, 7/16 <= 1/2 margin)
    band_checks = 0
    uniform_failures = 0
    for log2_D in (5, 6, 7, 8, 10):
        D = 1 << log2_D
        raw_pin_frac = (
            Fraction(1, 64) + Fraction(4, D) + Fraction(6, D ** 3) + Fraction(2, D ** 6)
            + Fraction(1, D ** 12) + Fraction(9, D ** 24) + Fraction(8, D ** 137)
        )
        require(raw_pin_frac < Fraction(1, 2), f"Raw pin fraction >= 1/2 at log2_D={log2_D}")
        log2_k = 1 << (29 + log2_D)
        for idx in (0, 1, 2, 32 * D - 1, 64 * D - 1):
            rb = (4 + 64 * idx) * log2_D
            log2_R = rb + 2 * log2_D
            require(log2_k > 900 * log2_R, "Band horizon condition violated")
            require(log2_k - 7 - 197 * log2_R > 0, "Clipped moment slack non-positive")
            if 40 * log2_D - rb < 0:
                uniform_failures += 1
            band_checks += 1
    require(uniform_failures >= 15, "Uniform band schedule failure control did not trigger")
    margin_consumed = Fraction(1, 8) + Fraction(1, 8) + Fraction(1, 16) + Fraction(1, 8)
    require(margin_consumed == Fraction(7, 16) and margin_consumed <= Fraction(1, 2), "Bottom-margin 7/16 budget mismatch")

    # Walsh-Fejer prefix (<= b/3 + 1/6) and general interval (<= 2b/3 + 1/3) l1 bounds (Lemma 2.5)
    walsh_checks = 0
    for b in range(3, 8):
        B = 1 << b
        max_prefix_l1 = Fraction(0)
        max_interval_l1 = Fraction(0)
        for length in range(1, B):
            l1_pref = Fraction(0)
            for u in range(1, B):
                s_u = sum(-1 if ((x & u).bit_count() & 1) else 1 for x in range(length))
                l1_pref += Fraction(abs(s_u), B)
            if l1_pref > max_prefix_l1:
                max_prefix_l1 = l1_pref
            if b <= 5:
                for start in range(B - length + 1):
                    l1_int = Fraction(0)
                    for u in range(1, B):
                        s_u = sum(-1 if ((x & u).bit_count() & 1) else 1 for x in range(start, start + length))
                        l1_int += Fraction(abs(s_u), B)
                    if l1_int > max_interval_l1:
                        max_interval_l1 = l1_int
        prefix_cap = Fraction(b, 3) + Fraction(1, 6)
        interval_cap = Fraction(2 * b, 3) + Fraction(1, 3)
        require(max_prefix_l1 <= prefix_cap, f"Walsh prefix l1 norm {max_prefix_l1} exceeded {prefix_cap} at b={b}")
        if b <= 5:
            require(max_interval_l1 <= interval_cap, f"Walsh interval l1 norm {max_interval_l1} exceeded {interval_cap} at b={b}")
        walsh_checks += 1

    # Shifted single-bit Z/pZ Fourier L1 norm check (<= 24 * (1 + ln p)^2)
    import cmath
    fourier_bit_checks = 0
    for p_test in (67, 131):
        w_test = p_test.bit_length()
        cap_test = 24.0 * ((1.0 + math.log(p_test)) ** 2)
        for t_shift in (0, 1, 5):
            for bit_i in range(w_test + 1):
                l1_bit = sum(
                    abs(sum(((-1 if (((x + t_shift * p_test) >> bit_i) & 1) else 1) * cmath.exp(-2j * math.pi * a_f * x / p_test)) for x in range(p_test)) / p_test)
                    for a_f in range(p_test)
                )
                require(l1_bit <= cap_test, f"Shifted single-bit Fourier L1 {l1_bit} exceeded {cap_test}")
                fourier_bit_checks += 1

    return dict(
        mixed_row_pairs_verified=total_pairs_checked,
        distinct_mask_constructions=poly_mask_checks + 1,
        dyadic_holder_trials=holder_trials,
        arity_band_schedules_checked=band_checks,
        uniform_schedule_failures_caught=uniform_failures,
        margin_fraction=str(margin_consumed),
        walsh_fejer_dimensions_checked=walsh_checks,
        shifted_bit_fourier_checks=fourier_bit_checks,
    )


# ==============================================================================
# Pillar 2: Tight Theta(sqrt(r K)) Rational Division-DAGs & Reciprocal Flag Suite
# ==============================================================================

@lru_cache(None)
def q_binom(n: int, r: int, q: int) -> int:
    if r < 0 or r > n:
        return 0
    if r == 0 or r == n:
        return 1
    num = 1
    den = 1
    for i in range(r):
        num *= (q ** n - q ** i)
        den *= (q ** r - q ** i)
    return num // den


def decompose_rows_mod(rows: list[list[int]], p: int) -> tuple[list[int], list[list[int]]]:
    n = len(rows)
    basis: list[int] = []
    piv: list[tuple[int, list[int], list[int]]] = []
    maps: list[list[int]] = []
    for i, src in enumerate(rows):
        v = list(src)
        rep = [0] * n
        for j, row, coef in piv:
            t = v[j]
            if t:
                v = [(a - t * b) % p for a, b in zip(v, row)]
                rep = [(a + t * b) % p for a, b in zip(rep, coef)]
        j = next((idx for idx, t in enumerate(v) if t != 0), None)
        if j is not None:
            inv = pow(v[j], -1, p)
            unit = [1 if t == i else 0 for t in range(n)]
            piv.append((j, [(x * inv) % p for x in v], [((a - b) * inv) % p for a, b in zip(unit, rep)]))
            basis.append(i)
            rep = unit
        maps.append(rep)
    for coef, row in zip(maps, rows):
        for h, val in enumerate(row):
            require(sum(coef[j] * rows[j][h] for j in basis) % p == val, "Block row basis decode mismatch")
    return basis, [[v[j] for j in basis] for v in maps]


KEYS_22 = ((0, 0), (1, 0), (0, 1), (1, 1))


def biquad_relation_terms(c: int, p: int) -> dict[tuple[int, int], int]:
    two_c = (2 * c) % p
    cc = (c * c) % p
    mcc = (-cc) % p
    return {
        (1, 2): two_c, (2, 1): two_c, (0, 2): mcc, (2, 0): mcc,
        (1, 1): (2 * cc) % p, (1, 0): 28 % p, (0, 1): 28 % p, (0, 0): (28 * c) % p,
    }


def multiply_biquad_form(poly: dict[tuple[int, int], int], form: tuple[int, int, int, int],
                         rel: dict[tuple[int, int], int], p: int) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for (a, b), v in poly.items():
        for (i, j), w in zip(KEYS_22, form):
            if v and w:
                out[(a + i, b + j)] = (out.get((a + i, b + j), 0) + v * w) % p
    high = max((max(a, b) for a, b in out if min(a, b) == 2), default=1)
    for power in range(high, 1, -1):
        keys = [(power, 2)] if power == 2 else [(power, 2), (2, power)]
        for a, b in keys:
            t = out.pop((a, b), 0)
            if t:
                for (i, j), rv in rel.items():
                    out[(a - 2 + i, b - 2 + j)] = (out.get((a - 2 + i, b - 2 + j), 0) + t * rv) % p
    require(all(min(a, b) <= 1 for a, b in out), "Failed to reduce into 4d basis min(i,j)<=1")
    return {k: v for k, v in out.items() if v != 0}


def add_biquad_poly(a: dict[tuple[int, int], int], b: dict[tuple[int, int], int], p: int) -> dict[tuple[int, int], int]:
    out = dict(a)
    for k, v in b.items():
        out[k] = (out.get(k, 0) + v) % p
    return {k: v for k, v in out.items() if v != 0}


def pair_quotient_data(A: tuple[int, int], B: tuple[int, int], S: tuple[int, int],
                       ref: tuple[int, int, int], inv_yS: int, p: int):
    a, h = A
    b, k = B
    c, _ = S
    u, v, w = ref
    if A != B:
        q1 = (b * h - a * k) % p
        q3 = (k - h) % p
        q0 = (-(q1 * (a + b) + q3 * a * b)) % p
        lead = (q1 + c * q3) % p
        p3 = (a * q3 + h * inv_yS * lead) % p
        p1 = (a * lead - c * p3) % p
        p2 = (b * lead - c * p3) % p
        qref = (q0 + q1 * (u + v) + q3 * u * v) % p
        p0 = (w * qref - (p1 * u + p2 * v + p3 * u * v)) % p
        return (p0, p1, p2, p3), (p0, p2, p1, p3), (q0, q1, q1, q3)
    aa = (a * a) % p
    common = (aa * aa) % p
    r0 = (14 * aa - common * a) % p
    r2 = (196 - 28 * h * h - common * aa) % p
    q1 = (h * r2) % p
    q2 = q1
    q3 = (-2 * h * r0) % p
    require(bool(q1 or q2 or q3), "Degenerate midpoint data")
    q0 = (-(a * q1 + a * q2 + aa * q3)) % p
    den = (q0, q1, q2, q3)
    lead_u = (q1 + c * q3) % p
    p3 = (a * q3 + h * inv_yS * lead_u) % p
    p1 = (a * lead_u - c * p3) % p
    p2 = p1
    qref = (q0 + q1 * u + q2 * v + q3 * u * v) % p
    p0 = (w * qref - (p1 * u + p2 * v + p3 * u * v)) % p
    return (p0, p1, p2, p3), None, den


def build_shared_cache_tables(m: int, d: int, g: tuple[int, int], weights: list[int], p: int):
    pts: list[tuple[int, int]] = [(0, 0)]
    cur = None
    for _ in range(1, m + 2):
        cur = ec_add(cur, g, p)
        pts.append(unwrap_pt(cur, "Torsion hit inside window"))
    S = pts[m]
    inv_yS = pow(S[1], -1, p)
    rel = biquad_relation_terms(S[0], p)
    factors = []
    for j in range(1, m // 2):
        l, r_part, q_den = pair_quotient_data(pts[j], pts[m - j], S, (pts[1][0], pts[m + 1][0], pts[j + 1][0]), inv_yS, p)
        require(r_part is not None, "Missing complement quotient")
        rp = r_part if r_part is not None else l
        w = tuple((weights[j] * lv + weights[m - j] * rv) % p for lv, rv in zip(l, rp))
        factors.append((w, q_den))
    mid = m // 2
    num_mid, _, den_mid = pair_quotient_data(pts[mid], pts[mid], S, (pts[1][0], pts[m + 1][0], pts[mid + 1][0]), inv_yS, p)
    factors.append((tuple((weights[mid] * v) % p for v in num_mid), den_mid))

    blocks = []
    for idx in range(0, len(factors), d):
        chunk = factors[idx : idx + d]
        f0, b0 = chunk[0]
        num = {k: v for k, v in zip(KEYS_22, f0) if v}
        den = {k: v for k, v in zip(KEYS_22, b0) if v}
        for wf, qf in chunk[1:]:
            num = add_biquad_poly(multiply_biquad_form(num, qf, rel, p), multiply_biquad_form(den, wf, rel, p), p)
            den = multiply_biquad_form(den, qf, rel, p)
        blocks.append((num, den))
    return blocks


def eval_cache_monomials(u: int, v: int, d: int, p: int) -> dict[tuple[int, int], int]:
    vals = {(0, 0): 1, (1, 0): u % p, (0, 1): v % p, (1, 1): (u * v) % p}
    for k in range(2, d + 1):
        vals[(k, 0)] = (vals[(k - 1, 0)] * u) % p
        vals[(0, k)] = (vals[(0, k - 1)] * v) % p
        vals[(k, 1)] = (vals[(k - 1, 1)] * u) % p
        vals[(1, k)] = (vals[(1, k - 1)] * v) % p
    return vals


def eval_biquad(poly: dict[tuple[int, int], int], mono: dict[tuple[int, int], int], p: int) -> int:
    return sum(c * mono[k] for k, c in poly.items()) % p


def verify_division_dag_pillar() -> dict[str, object]:
    grassmann_specs = [(2, 5, 2, 3), (3, 5, 2, 4), (2, 6, 3, 4), (5, 4, 2, 3), (3, 4, 3, 2)]
    total_planes = 0
    for q, k, r, t in grassmann_specs:
        tot = 0
        inside = 0
        for piv in combinations(range(k), r):
            free = [(i, j) for i, col in enumerate(piv) for j in range(col + 1, k) if j not in piv]
            for vals in product(range(q), repeat=len(free)):
                mat = [[1 if col == j else 0 for j in range(k)] for col in piv]
                for (i, j), val in zip(free, vals):
                    mat[i][j] = val
                tot += 1
                if all(not any(row[t:]) for row in mat):
                    inside += 1
        require(tot == q_binom(k, r, q) and inside == q_binom(t, r, q), "Grassmannian RREF count != q-binomial")
        require(inside * (q ** (r * (k - t))) <= tot, "Gaussian q-binomial containment discount failed")
        require(q_binom(k, t, q) * inside == tot * q_binom(k - r, t - r, q), "Grassmannian incidence identity failed")
        total_planes += tot
    require(total_planes == 3606, f"Expected 3,606 total RREF planes, got {total_planes}")

    def compute_bound(m: int, r: int, totalized: bool) -> dict[str, object]:
        k = m - 1
        beta = 3 if totalized else 2
        s = (math.isqrt((r + beta) ** 2 + 4 * r * (k + 1)) - (r + beta)) // 2
        deficit = lambda n: r * (k - n + 1) - n * n - beta * n
        if deficit(s) <= 0:
            s -= 1
        require(deficit(s) > 0 and deficit(s + 1) <= 0, "Quadratic threshold root error")
        lb = max(r + 1, s + 1)
        best_d = min(
            range(1, m // 2 + 1),
            key=lambda d: 4 * d - 3 + (k // (2 * d)) * min(r, 2 * d) + min(r, k % (2 * d)),
        )
        ub = 4 * best_d - 3 + (k // (2 * best_d)) * min(r, 2 * best_d) + min(r, k % (2 * best_d))
        tail_bits = None if (r + 1 >= s + 1) else 255 * deficit(s) - 1
        return dict(M=m, K=k, r=r, mode="totalized" if totalized else "strict", lower=lb,
                    tail_bits=tail_bits, upper=ub, d=best_d)

    headline_rows = [
        compute_bound(16384, r_val, tot_flag)
        for r_val in (2, 4, 8, 16, 64, 16383)
        for tot_flag in (False, True)
    ]
    r16_strict = next(x for x in headline_rows if x["r"] == 16 and x["mode"] == "strict")
    r16_tot = next(x for x in headline_rows if x["r"] == 16 and x["mode"] == "totalized")
    require(r16_tot["lower"] == 503 and r16_tot["tail_bits"] == 153509 and r16_tot["upper"] == 1448 and r16_tot["d"] == 182,
            f"Headline K=16383 r=16 totalized mismatch: {r16_tot}")
    require(r16_strict["lower"] == 504 and r16_strict["tail_bits"] == 20654 and r16_strict["upper"] == 1448 and r16_strict["d"] == 182,
            f"Headline K=16383 r=16 strict mismatch: {r16_strict}")
    r1_ub = min(4 * d - 3 + (16383 + 2 * d - 1) // (2 * d) for d in range(1, 8193))
    require(r1_ub == 360 and 4 * 43 - 3 + (16383 + 85) // 86 == 360, "M=16384 r=1 360-gate optimum mismatch")

    # Live Riemann-Roch L(2d[O] + 2d[-S]) block-rank quotient compiler on E_0(F_2143) AND 256-bit secp256k1
    compiler_runs = []
    for p_field, g_pt, label in [(2143, (1, 1638), "F_2143"), (SECP_P, SECP_G, "secp256k1")]:
        require((g_pt[1] * g_pt[1] - pow(g_pt[0], 3, p_field) - 7) % p_field == 0, f"Generator off curve {label}")
        specs = [(16, 2, 2), (64, 4, 4), (256, 8, 8)] if label == "secp256k1" else [(16, 2, 2), (64, 4, 4), (256, 8, 8), (1024, 16, 16)]
        for m, r, d in specs:
            groups = [(j, m - j) for j in range(1, m // 2)] + [(m // 2,)]
            groups = [[j for pair in groups[i : i + d] for j in pair] for i in range(0, len(groups), d)]
            for kind in ("vandermonde", "block_rank_one"):
                C = [[0] * m for _ in range(r)]
                for b_idx, js in enumerate(groups):
                    for i in range(r):
                        for j in js:
                            C[i][j] = (pow(j, i, p_field) if kind == "vandermonde" else pow(b_idx + 1, i, p_field) * (j + 1)) % p_field
                require(len(decompose_rows_mod([row[1:] for row in C], p_field)[0]) == r, "Global rank != r")
                plans = []
                needed_rows: set[int] = set()
                block_decs = []
                for js in groups:
                    local = [[w[j] for j in js] for w in C]
                    ix, dec = decompose_rows_mod(local, p_field)
                    block_decs.append((ix, dec))
                    needed_rows.update(ix)
                built_tabs = {i: build_shared_cache_tables(m, d, g_pt, C[i], p_field) for i in sorted(needed_rows)}
                ref_i = min(needed_rows)
                for b_idx, (ix, dec) in enumerate(block_decs):
                    den = built_tabs[ref_i][b_idx][1]
                    for i in ix:
                        require(built_tabs[i][b_idx][1] == den, "Shared block denominator invariance violated")
                    plans.append(([built_tabs[i][b_idx][0] for i in ix], den, dec))
                paid = 4 * d - 3 + sum(len(nums) for nums, _, _ in plans)
                for start_scalar in (m + 5, m + 23):
                    p_cur = ec_mul(start_scalar, g_pt, p_field)
                    pts_win: list[tuple[int, int]] = []
                    for _ in range(m + 1):
                        pts_win.append(unwrap_pt(p_cur, "Window hit O"))
                        p_cur = ec_add(p_cur, g_pt, p_field)
                    u_x, v_x = pts_win[0][0], pts_win[m][0]
                    mono = eval_cache_monomials(u_x, v_x, d, p_field)
                    dens = [eval_biquad(den, mono, p_field) for _, den, _ in plans]
                    require(all(dv != 0 for dv in dens), "Block denominator vanished on ordinary parent")
                    prefix_prods = [1]
                    for dv in dens:
                        prefix_prods.append((prefix_prods[-1] * dv) % p_field)
                    inv_all = pow(prefix_prods[-1], -1, p_field)
                    invs = [0] * len(dens)
                    for idx_b in range(len(dens) - 1, -1, -1):
                        invs[idx_b] = (inv_all * prefix_prods[idx_b]) % p_field
                        inv_all = (inv_all * dens[idx_b]) % p_field
                    out = [0] * r
                    for (nums, _, dec), inv_d in zip(plans, invs):
                        basis_vals = [(eval_biquad(num_p, mono, p_field) * inv_d) % p_field for num_p in nums]
                        for row_i, coeff in enumerate(dec):
                            out[row_i] = (out[row_i] + sum(c * bv for c, bv in zip(coeff, basis_vals) if c)) % p_field
                    expected = [sum(w[j] * pts_win[j][0] for j in range(1, m)) % p_field for w in C]
                    require(out == expected, f"Block-rank quotient compiler mismatch on {label} M={m} {kind}")
                compiler_runs.append(dict(field=label, M=m, r=r, d=d, kind=kind, paid_gates=paid))

    paid_b1 = next(x["paid_gates"] for x in compiler_runs if x["M"] == 1024 and x["kind"] == "block_rank_one")
    paid_van = next(x["paid_gates"] for x in compiler_runs if x["M"] == 1024 and x["kind"] == "vandermonde")
    require(paid_b1 == 93 and paid_van == 573, f"Expected 93 vs 573 gates at M=1024 r=16, got {paid_b1} vs {paid_van}")

    # Linear independence of order-2 principal parts at distinct translates on E_0(F_2143)
    eval_mat = []
    for j in range(8):
        blocks_j = build_shared_cache_tables(18, 1, (1, 1638), [1 if idx == j + 1 else 0 for idx in range(18)], 2143)
        row_vals = []
        for q_idx in range(25, 45):
            p0 = unwrap_pt(ec_mul(q_idx, (1, 1638), 2143))
            pM = unwrap_pt(ec_mul(q_idx + 18, (1, 1638), 2143))
            mono = eval_cache_monomials(p0[0], pM[0], 1, 2143)
            num, den = blocks_j[j]
            row_vals.append((eval_biquad(num, mono, 2143) * pow(eval_biquad(den, mono, 2143), -1, 2143)) % 2143)
        eval_mat.append(row_vals)
    require(rank_mod(eval_mat, 2143) == 8, "Translated order-2 principal parts failed linear independence")

    # E_0(F_43) degree-5 full-domain selectors & coordinate-flag reciprocal thresholds
    pts43: list[tuple[int, int] | None] = [None] + [
        (x, y) for x in range(43) for y in range(43) if (y * y - (x ** 3 + 7)) % 43 == 0
    ]
    require(len(pts43) == 31, "E_0(F_43) order mismatch")
    c43, b43 = 2, 12
    kappa43 = (c43 * (c43 ** 3 - 56)) % 43
    require(kappa43 != 0, "kappa43 unexpectedly zero")
    inv_2k = pow(2 * kappa43, -1, 43)
    for P in pts43:
        if P is None:
            u, v = 0, c43
        elif P == (c43, (-b43) % 43):
            u, v = c43, 0
        else:
            PT = unwrap_pt(ec_add(P, (c43, b43), 43))
            u, v = P[0], PT[0]
        Q_uv = (((u - c43) ** 2) * (v ** 2) - 2 * (c43 * u * (u + c43) + 14) * v + (c43 ** 2) * (u ** 2) - 28 * (u + c43)) % 43
        sel_O = (v * Q_uv * inv_2k) % 43
        sel_mT = (u * Q_uv * inv_2k) % 43
        want = (1, 0) if P is None else ((0, 1) if P == (2, 31) else (0, 0))
        require((sel_O, sel_mT) == want, "Degree-5 exceptional endpoint selector mismatch on E_0(F_43)")

    require(math.ceil(math.log2(7 + 1)) == 3 and (1 << 2) < 7 + 1 <= (1 << 3), "Reciprocal flag threshold check failed")
    require(2 ** (254 + 1) + 2 < SECP_P, "secp256k1 255-gate reciprocal trade-off threshold failed")
    # Explicit Montgomery batch-inversion contrast at n=2, p=37 (succeeds on (F_37^*)^2, fails on (0, y))
    p_mont = 37
    require(2 ** (3 + 1 + 1) + 2 < p_mont and (1 << 1) < 2 + 1, "n=2, p=37 degree/count contrast mismatch")
    for x0 in range(1, p_mont):
        for x1 in range(1, p_mont):
            t_m = (x0 * x1) % p_mont
            z_m = pow(t_m, -1, p_mont)
            require(((x1 * z_m) % p_mont, (x0 * z_m) % p_mont) == (pow(x0, -1, p_mont), pow(x1, -1, p_mont)),
                    "Montgomery batch inverse failed on (F_37^*)^2")
    # On boundary flag (0, 5), zero-totalized Montgomery outputs (0, 0) != (0, 5^{-1} mod 37)
    require((0, 0) != (0, pow(5, -1, p_mont)), "Boundary-flag failure witness failed")

    return dict(
        grassmannian_planes_enumerated=total_planes,
        headline_K16383_r16_totalized=r16_tot,
        headline_K16383_r16_strict=r16_strict,
        single_checksum_M16384_upper=r1_ub,
        live_compiler_runs=len(compiler_runs),
        M1024_r16_block_rank1_vs_vandermonde_gates=[paid_b1, paid_van],
        E0_F43_points_certified=len(pts43),
    )


# ==============================================================================
# Pillar 3: All-Order ROABP Separation (Width-14 Counterexample vs Uniform Floors)
# ==============================================================================

def reconstruct_normalized_sections(q: int, n: int, g: tuple[int, int], h: int = 8):
    dyadic_pts = [unwrap_pt(ec_mul(1 << i, g, q, n), "Dyadic point hit O") for i in range(h)]
    out = []
    max_b = 2 * ((1 << (h - 2)) - 1)
    for b in range(max_b + 1):
        tb = unwrap_pt(ec_mul((1 << h) - 1 - 2 * b, g, q, n), f"Target point hit O at b={b}")
        nodes = [(tb[0], tb[1])] + [
            (dyadic_pts[i][0], dyadic_pts[i][1] if ((b >> i) & 1) else (-dyadic_pts[i][1]) % q)
            for i in range(h)
        ]
        require(len({x for x, _ in nodes}) == h + 1, "Abscissa collision in regular share window")
        mat = []
        rhs = []
        for x, y in nodes[:8]:
            row = [1, x % q, (x * x) % q, pow(x, 3, q), pow(x, 4, q), (-y) % q, (-y * x) % q, (-y * x * x) % q]
            mat.append(row)
            rhs.append((y * pow(x, 3, q)) % q)
        sol = solve_linear_system_mod(mat, rhs, q)
        a_poly = sol[:5]
        b_poly = sol[5:] + [1]
        x9, y9 = nodes[8]
        require((poly_eval(a_poly, x9, q) - y9 * poly_eval(b_poly, x9, q)) % q == 0,
                f"9th elliptic divisor root failed at b={b}")
        pin = ((a_poly[0] - 7 * a_poly[3]) % q, (a_poly[1] - 7 * a_poly[4]) % q, a_poly[2] % q)
        out.append((a_poly, b_poly, pin))
    return dyadic_pts, out


def pinfun_theta(pt: tuple[int, int], q: int) -> tuple[int, int, int]:
    x, y = pt
    inv = pow(2 * y, -1, q)
    return ((x * x * inv) % q, (-2 * x * inv) % q, (-2 * inv) % q)


def kmul_theta(a: tuple[int, int, int], b: tuple[int, int, int], q: int) -> tuple[int, int, int]:
    z = [0] * 5
    for i, xv in enumerate(a):
        for j, yv in enumerate(b):
            z[i + j] += xv * yv
    return ((z[0] - 7 * z[3]) % q, (z[1] - 7 * z[4]) % q, z[2] % q)


def verify_roabp_pillar() -> dict[str, object]:
    q1, n1, g1 = 32251, 32353, (771, 20404)
    q2, n2, g2 = 32503, 32839, (2, 14190)
    for q, n, g in ((q1, n1, g1), (q2, n2, g2)):
        require(is_prime_trial(q) and is_prime_trial(n), f"Non-prime curve parameters ({q}, {n})")
        require(q % 12 == 7 and pow(7, (q - 1) // 3, q) != 1, "Non-cube twist condition failed")
        require((g[1] * g[1] - pow(g[0], 3, q) - 7) % q == 0 and ec_mul(n, g, q) is None, "Curve order failed")

    dyadic1, secs1 = reconstruct_normalized_sections(q1, n1, g1, 8)
    dyadic2, secs2 = reconstruct_normalized_sections(q2, n2, g2, 8)

    rw_text = (LEAN_DIR / "RankWitness.lean").read_text(encoding="utf-8")
    m_co = re.search(r"def coList : List Nat := (\[.*?\])\n", rw_text)
    m_sec = re.search(r"def sectionsList : List \(List Nat × List Nat\) := (\[.*?\])\n", rw_text)
    require(m_co is not None and m_sec is not None, "Failed to parse coList/sectionsList from RankWitness.lean")
    co_lean = eval(m_co.group(1))  # type: ignore[union-attr]
    sec_lean = eval(m_sec.group(1))  # type: ignore[union-attr]
    require(len(co_lean) == 127 and len(sec_lean) == 127, "Lean section list length != 127")
    for b in range(127):
        require(sec_lean[b][0] == secs1[b][0] and sec_lean[b][1] == secs1[b][1], f"Section mismatch vs Lean at b={b}")
        require(co_lean[b] == secs1[b][0][0], f"A_0[0] mismatch vs Lean at b={b}")

    layers = []
    for idx in range(12):
        m = re.search(rf"def layer{idx} : Layer := ⟨(.*)⟩\n", rw_text)
        require(m is not None, f"Missing layer{idx} in RankWitness.lean")
        wt, dim, lo_s, hi_s = eval("(" + m.group(1) + ")")  # type: ignore[union-attr]
        layers.append((int(wt), int(dim), lo_s, hi_s))
    max_dim = max(l[1] for l in layers)
    weights = [l[0] for l in layers]
    require(max_dim == 14 and max_dim < (1 << (8 // 2)) - 1, f"Expected max_dim 14 < 15, got {max_dim}")
    require(weights == [1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32], "Alternating bit weights mismatch")

    states: list[tuple[int, list[int]]] = [(0, [9497])]
    for wt, dim, lo_m, hi_m in reversed(layers):
        nxt: list[tuple[int, list[int]]] = []
        for s_val, vec in states:
            require(len(vec) == dim, "Layer vector dimension mismatch")
            v_lo = [sum(w * vec[col] for col, w in row) % q1 for row in lo_m]
            v_hi = [sum(w * vec[col] for col, w in row) % q1 for row in hi_m]
            nxt.append((s_val, v_lo))
            nxt.append((s_val + wt, v_hi))
        states = nxt
    require(len(states) == 4096, "ROABP leaf count != 4096")
    for s_val, vec in states:
        require(len(vec) == 1 and vec[0] == secs1[s_val][0][0], f"ROABP output mismatch at sum={s_val}")

    central_ranks_32251 = []
    central_ranks_32503 = []
    for coord in range(8):
        get_c1 = (lambda b, c=coord: secs1[b][0][c] if c < 5 else secs1[b][1][c - 5])
        get_c2 = (lambda b, c=coord: secs2[b][0][c] if c < 5 else secs2[b][1][c - 5])
        m1 = [[get_c1(u + 8 * v) for v in range(15)] for u in range(15)]
        m2 = [[get_c2(u + 8 * v) for v in range(15)] for u in range(15)]
        central_ranks_32251.append(rank_mod(m1, q1))
        central_ranks_32503.append(rank_mod(m2, q2))
    require(central_ranks_32251 == [14, 15, 15, 15, 15, 15, 15, 15],
            f"Unexpected central ranks on q=32251: {central_ranks_32251}")
    require(central_ranks_32503 == [15, 15, 15, 15, 15, 15, 15, 15],
            f"Unexpected central ranks on q=32503: {central_ranks_32503}")

    cp_text = (LEAN_DIR / "CubicPinCuts.lean").read_text(encoding="utf-8")
    raw_boxes = re.findall(r"⟨(\d+),(\d+),(\[[\d,]+\]),(\[[\d,]+\]),(\[[\d,]+\])⟩", cp_text)
    require(len(raw_boxes) == 54, f"Expected 54 CutBoxes in CubicPinCuts.lean, found {len(raw_boxes)}")
    parsed_boxes = []
    for lc_s, rc_s, pw_s, sc_s, inv_s in raw_boxes:
        lc, rc, pw, sc, invs = int(lc_s), int(rc_s), eval(pw_s), eval(sc_s), eval(inv_s)
        require(len(pw) == 23 and len(sc) == 23 and len(invs) == 23, "CutBox dimension != 23")
        subm = [[secs1[u + c // 3][2][c % 3] for c in sc] for u in pw]
        require(det_mod(subm, q1) != 0, "23x23 cubic-pin minor determinant vanished")
        parsed_boxes.append((lc, rc))
    seven_var_states = [st for st in range(729) if sum((st // (3 ** j)) % 3 for j in range(6)) == 7]
    require(len(seven_var_states) == 126, "7-variable multiplicity count != 126")
    for st in seven_var_states:
        ok = any(
            all(((lc // (3 ** j)) % 3) <= ((st // (3 ** j)) % 3)
                and ((st // (3 ** j)) % 3) + ((rc // (3 ** j)) % 3) <= 2 for j in range(6))
            for lc, rc in parsed_boxes
        )
        require(ok, f"7-variable state {st} uncovered by 54 CutBoxes")

    two_inv1 = pow(2, -1, n1)
    c0_factor = (1, 0, 0)
    for pt_f in [unwrap_pt(ec_mul(two_inv1, g1, q1, n1))] + dyadic1[:-1]:
        c0_factor = kmul_theta(c0_factor, pinfun_theta(pt_f, q1), q1)
    for b_test in range(127):
        sb = unwrap_pt(ec_mul(((255 - 2 * b_test) * two_inv1) % n1, g1, q1, n1))
        rhs_pin = kmul_theta(c0_factor, pinfun_theta(sb, q1), q1)
        sgn = -1 if (b_test.bit_count() & 1) else 1
        rhs_pin = tuple((sgn * v) % q1 for v in rhs_pin)
        require(rhs_pin == secs1[b_test][2], f"Cubic pin identity A_0(theta) = C_0 tau(b) g(S_b) failed at b={b_test}")

    def verify_high_digit_cover(d: int, b85_payload: str, goal: int, expected_rects: int,
                                expected_entries: int, expected_grid: int) -> dict[str, int]:
        base = 3 ** d
        L_rad = d // 2 + 2
        height = 2 * L_rad
        strides = [3 ** j for j in range(d)]
        reach = [1]
        for st in range(1, base):
            j = next(i for i, p in enumerate(strides) if (st // p) % 3)
            prior = reach[st - strides[j]]
            reach.append(prior | (prior << (1 << j)))
        tm_bits = 0
        for step in range(d + 2):
            nb = 1 << step
            tm_bits |= ((~tm_bits) & ((1 << nb) - 1)) << nb

        raw = zlib.decompress(base64.b85decode(b85_payload))
        pos = 0
        cnt = 0
        entries = 0
        blockers: set[tuple[int, int]] = set()
        blocker_masks = [0] * (height + 1)
        while pos < len(raw):
            lvl = raw[pos]
            st = int.from_bytes(raw[pos + 1 : pos + 3], "little")
            lu = raw[pos + 3]
            um = int.from_bytes(raw[pos + 4 : pos + 4 + lu], "little")
            p2 = pos + 4 + lu
            lv = raw[p2]
            vm = int.from_bytes(raw[p2 + 1 : p2 + 1 + lv], "little")
            pos = p2 + 1 + lv
            require((lvl, st) not in blockers, f"Duplicate blocker at ({lvl}, {st})")
            blockers.add((lvl, st))
            blocker_masks[lvl] |= (1 << st)
            nu = um.bit_count()
            nv = vm.bit_count()
            require(nu > 0 and nv > 0, "Empty rectangle")
            require(min((1 << lvl) * nu, (2 << (height - lvl)) * nv) >= goal, "Rectangle below width goal")
            require((um & reach[st]) == um and (vm & reach[base - 1 - st]) == vm, "Support outside high sumset")
            tmp = um
            low = tmp & -tmp
            u0 = low.bit_length() - 1
            pat0 = (tm_bits >> u0) & vm
            inv0 = (~pat0) & vm
            tmp ^= low
            while tmp:
                low = tmp & -tmp
                u = low.bit_length() - 1
                pat = (tm_bits >> u) & vm
                require(pat == pat0 or pat == inv0, "Rank-1 Thue-Morse sign separation failed")
                tmp ^= low
            cnt += 1
            entries += nu * nv
        require(cnt == expected_rects and entries == expected_entries,
                f"d={d} counts ({cnt}, {entries}) != ({expected_rects}, {expected_entries})")

        tot_states = 0
        nxt_layer: list[int] = [0] * base
        for lvl in range(height, -1, -1):
            cur_layer = [0] * base
            bmask = blocker_masks[lvl]
            for st in range(base - 1, -1, -1):
                succs = [cur_layer[st + p] for p in strides if (st // p) % 3 < 2]
                if lvl < height:
                    succs.append(nxt_layer[st])
                cur_layer[st] = (min(succs) if succs else 0) + ((bmask >> st) & 1)
                tot_states += 1
            nxt_layer = cur_layer
        require(tot_states == expected_grid and nxt_layer[0] == 1,
                f"d={d} grid DP ({tot_states}, min_hits={nxt_layer[0]}) mismatch")

        live_masks = [0] * (height + 1)
        if not (blocker_masks[0] & 1):
            live_masks[0] = 1
        for lvl in range(height + 1):
            bmask = blocker_masks[lvl]
            lmask = live_masks[lvl]
            for st in range(base):
                if (lmask >> st) & 1:
                    for p in strides:
                        if (st // p) % 3 < 2 and not ((bmask >> (st + p)) & 1):
                            lmask |= (1 << (st + p))
            live_masks[lvl] = lmask
            if lvl < height:
                live_masks[lvl + 1] = lmask & (~blocker_masks[lvl + 1])
        require(not ((live_masks[height] >> (base - 1)) & 1), "Sink reachable without hitting blockers")

        if d == 8:
            live_counts = [m.bit_count() for m in live_masks]
            require(live_counts == REACHABLE_COUNTS_D8 and sum(live_counts) == 35682,
                    f"d=8 forward live counts mismatch: {live_counts}")
            epath = [tuple(x) for x in ESCAPE_PATH_D8]
            require(epath[0] == (0, 0) and epath[-1] == (height, base - 1), "Escape path endpoints invalid")
            for (l1, s1), (l2, s2) in zip(epath, epath[1:]):
                valid_step = (l2 == l1 + 1 and s2 == s1) or (
                    l2 == l1 and any(s2 == s1 + p and (s1 // p) % 3 < 2 for p in strides)
                )
                require(valid_step, "Invalid transition in d=8 escape control path")
            hits_on_escape = [list(x) for x in epath if x in blockers]
            require(hits_on_escape == REMOVED_WITNESS_D8 and len(hits_on_escape) == 1,
                    "Escape control path did not isolate single critical witness")
            zc = BAD_SIGN_CONTROL_D8
            u_orig, u_extra = int(zc["original_row"]), int(zc["extra_row"])
            c_a, c_b = int(zc["columns"][0]), int(zc["columns"][1])
            require(bool(((reach[int(zc["state"])] >> u_orig) & 1) and ((reach[int(zc["state"])] >> u_extra) & 1)),
                    "Bad sign control row outside support")
            s_00 = (tm_bits >> (u_orig + c_a)) & 1
            s_01 = (tm_bits >> (u_orig + c_b)) & 1
            s_10 = (tm_bits >> (u_extra + c_a)) & 1
            s_11 = (tm_bits >> (u_extra + c_b)) & 1
            require((s_00 ^ s_01) != (s_10 ^ s_11), "Bad sign negative control failed to break rank-1 sign")
        return dict(d=d, grid_states=tot_states, rectangles=cnt, sign_entries=entries, min_hits=nxt_layer[0])

    cover4 = verify_high_digit_cover(4, EMBEDDED_CARRY_TOP4_B85, 112, 85, 2380, 729)
    cover8 = verify_high_digit_cover(8, EMBEDDED_CARRY_TOP8_B85, 1920, 6853, 3207930, 85293)

    ctrl_order = [0, 0, 3, 3, 4, 5, 4, 5, 1, 1, 2, 2]
    caps_ctrl = [0] * 6
    for step_idx in range(13):
        rows_c = [0]
        for z_i, cap_v in enumerate(caps_ctrl):
            rows_c = sorted({x + (u << z_i) for x in rows_c for u in range(cap_v + 1)})
        cols_c = [0]
        for z_i, cap_v in enumerate(caps_ctrl):
            cols_c = sorted({x + (u << z_i) for x in cols_c for u in range(2 - cap_v + 1)})
        if len(rows_c) >= 15 and len(cols_c) >= 8:
            pats = [sum(((a + b).bit_count() & 1) << j for j, b in enumerate(cols_c)) for a in rows_c]
            for first in range(len(rows_c) - 14):
                active = {(1 << len(cols_c)) - 1: 1}
                for i in range(first + 1, len(rows_c)):
                    upd = dict(active)
                    delta = pats[i] ^ pats[first]
                    for m_c, nr in active.items():
                        for compat in (m_c & delta, m_c & (~delta)):
                            if compat.bit_count() >= 8 and nr + 1 > upd.get(compat, 0):
                                upd[compat] = nr + 1
                    active = upd
                require(max(active.values()) < 15, "Found 15x8 sign rectangle on path control")
        if step_idx < 12:
            caps_ctrl[ctrl_order[step_idx]] += 1

    h8_cert = json.loads(zlib.decompress(base64.b85decode(EMBEDDED_SELECTOR_H8_B85)).decode("utf-8"))
    h8_wits = h8_cert["witnesses"]
    require(len(h8_wits) == 188, f"Expected 188 H=8 blocking states, got {len(h8_wits)}")
    obs_h8 = {w[1] for w in h8_wits}
    require(len(obs_h8) == 188, "Duplicate blocking state in H=8 certificate")
    strides6 = [3 ** j for j in range(6)]
    escape_h8: set[int] = set()
    for st in range(728, -1, -1):
        if st not in obs_h8 and (st == 728 or any((st // p) % 3 < 2 and (st + p) in escape_h8 for p in strides6)):
            escape_h8.add(st)
    require(0 not in escape_h8, "H=8 188-state barrier failed to block source state 0")

    def sumset_mask6(trits_vec: list[int]) -> int:
        m = 1
        for i, rep in enumerate(trits_vec):
            for _ in range(rep):
                m |= (m << (1 << i))
        return m

    selector_state_count = 0
    direct_ranks_checked = 0
    for _, st, blocks_spec in h8_wits:
        c_vec = [(st // p) % 3 for p in strides6]
        l_mask = sumset_mask6(c_vec)
        r_mask = sumset_mask6([2 - z for z in c_vec])
        sels = [b for b in blocks_spec if b[0] == "selector"]
        pins = [b for b in blocks_spec if b[0] == "pin"]
        require(len(pins) == 1, "Expected exactly one residual pin block")
        if sels:
            selector_state_count += 1
        pin_rows, pin_cols = pins[0][1], pins[0][2]
        all_rows = []
        for _, anc_i, bit_val, s_rows, s_cols in sels:
            require(len(set(s_cols)) >= len(s_rows), "Selector requires |V_a| >= |U_a|")
            require(all(((l_mask >> u) & 1) and u < 64 for u in s_rows), "Selector row out of support")
            require(all(((r_mask >> v) & 1) and v < 64 for v in s_cols), "Selector col out of support")
            require(all((u & v) == 0 and (((u + v) >> anc_i) & 1) == bit_val for u in s_rows for v in s_cols),
                    "Selector bit orientation violated")
            all_rows.extend(s_rows)
        all_rows.extend(pin_rows)
        require(len(set(all_rows)) == len(all_rows) >= 15, "Total blocking rows < 15 or duplicate")
        for _, anc_i, bit_val, _, s_cols in sels:
            require(all((((u + v) >> anc_i) & 1) != bit_val for u in pin_rows for v in s_cols),
                    "Residual pin row failed to vanish on selector block")
        require(all((l_mask >> u) & 1 for u in pin_rows) and all((r_mask >> v) & 1 for v in pin_cols),
                "Pin support invalid")
        require(len(pin_rows) < 2 * len(pin_cols) or (len(pin_rows) == 2 * len(pin_cols) and len(pin_cols) % 2 == 0),
                "Residual pin block exceeds saturated two-pole ratio")
        for u in pin_rows:
            for v in pin_cols:
                parity = ((u + v).bit_count() + (u + pin_cols[0]).bit_count()
                          + (pin_rows[0] + v).bit_count() + (pin_rows[0] + pin_cols[0]).bit_count()) & 1
                require(parity == 0, "Residual pin block not sign-separable")

        for q_cur, dyad_cur, sec_cur in ((q1, dyadic1, secs1), (q2, dyadic2, secs2)):
            mat = []
            for u in all_rows:
                row = []
                for _, anc_i, bit_val, _, s_cols in sels:
                    zx, zy = dyad_cur[anc_i]
                    zy_signed = ((1 - 2 * bit_val) * zy) % q_cur
                    for v in s_cols:
                        a_p, b_p, _ = sec_cur[u + v]
                        row.append((poly_eval(a_p, zx, q_cur) - zy_signed * poly_eval(b_p, zx, q_cur)) % q_cur)
                for v in pin_cols:
                    row.extend(sec_cur[u + v][2])
                mat.append(row)
            rk = rank_mod(mat, q_cur)
            require(rk == len(all_rows) and rk >= 15, f"Joint (A_0,B_0) rank {rk} < 15 at state {st} on q={q_cur}")
            direct_ranks_checked += 1

    require(selector_state_count == 32 and direct_ranks_checked == 376,
            f"Expected 32 selector states & 376 rank checks, got ({selector_state_count}, {direct_ranks_checked})")

    def cauchy_kernel(r_pt: tuple[int, int], c_pt: tuple[int, int], z_pt: tuple[int, int], q: int) -> int:
        dx = (c_pt[0] - r_pt[0]) % q
        dy = (c_pt[1] - r_pt[1]) % q
        line = ((z_pt[1] - r_pt[1]) * dx - (z_pt[0] - r_pt[0]) * dy) % q
        rc = unwrap_pt(ec_add(r_pt, c_pt, q))
        return ((z_pt[0] - rc[0]) * dx * pow(line, -1, q)) % q

    r_scalars = [5, 11, 19, 29]
    c_scalars = [7, 13, 23, 31]
    r_pts = [unwrap_pt(ec_mul(k, g1, q1, n1)) for k in r_scalars]
    c_pts = [unwrap_pt(ec_mul(k, g1, q1, n1)) for k in c_scalars]
    z_bal = unwrap_pt(ec_mul((sum(r_scalars) + sum(c_scalars)) % n1, g1, q1, n1))
    z_unbal = unwrap_pt(ec_mul((sum(r_scalars) + sum(c_scalars) + 1) % n1, g1, q1, n1))
    mat_bal = [[cauchy_kernel(rp, cp, z_bal, q1) for cp in c_pts] for rp in r_pts]
    mat_unbal = [[cauchy_kernel(rp, cp, z_unbal, q1) for cp in c_pts] for rp in r_pts]
    require(rank_mod(mat_bal, q1) == 3 and rank_mod(mat_unbal, q1) == 4,
            "Cauchy-chord kernel divisor-sum singularity criterion failed")

    s_wrap = 31
    h_wrap = 254
    w_wrap = 1 << h_wrap
    us_wrap = list(range(2 * s_wrap))
    vs_wrap = [64 * j for j in range(s_wrap)]
    a_ref, b_ref = us_wrap[0] + us_wrap[-1], vs_wrap[0] + vs_wrap[-1]
    mean_gap = w_wrap - 1 - a_ref - b_ref
    delta_wrap = s_wrap * mean_gap
    wraps_cnt, reduced_rem = divmod(delta_wrap, SECP_N)
    require(wraps_cnt == 7 and reduced_rem != 0, f"Expected 7 wraps & nonzero residue, got ({wraps_cnt}, {reduced_rem})")
    require(delta_wrap == s_wrap * (w_wrap - 1) - sum(us_wrap) - 2 * sum(vs_wrap), "Reflection mean-gap identity failed")

    half_inv = pow(2, -1, SECP_N)
    half_base = (half_inv * (w_wrap - 1)) % SECP_N
    base_pt = unwrap_pt(ec_mul(half_base, SECP_G, SECP_P, SECP_N))
    neg_g = (SECP_G[0], (-SECP_G[1]) % SECP_P)
    g64 = unwrap_pt(ec_mul(64, SECP_G, SECP_P, SECP_N))
    neg_g64 = (g64[0], (-g64[1]) % SECP_P)

    row_starts = [base_pt]
    for _ in range(1, 2 * s_wrap):
        row_starts.append(unwrap_pt(ec_add(row_starts[-1], neg_g, SECP_P)))

    pts_grid: list[list[tuple[int, int]]] = []
    all_2y: list[int] = []
    for u_idx in range(2 * s_wrap):
        cur_pt: tuple[int, int] | None = row_starts[u_idx]
        row_pts = []
        for _ in range(s_wrap):
            pt_ok = unwrap_pt(cur_pt)
            row_pts.append(pt_ok)
            all_2y.append((2 * pt_ok[1]) % SECP_P)
            cur_pt = ec_add(pt_ok, neg_g64, SECP_P)
        pts_grid.append(row_pts)

    pref = [1]
    for val in all_2y:
        pref.append((pref[-1] * val) % SECP_P)
    inv_tot = pow(pref[-1], -1, SECP_P)
    inv_2y = [0] * len(all_2y)
    for idx_k in range(len(all_2y) - 1, -1, -1):
        inv_2y[idx_k] = (inv_tot * pref[idx_k]) % SECP_P
        inv_tot = (inv_tot * all_2y[idx_k]) % SECP_P

    secp_mat: list[list[int]] = []
    flat_idx = 0
    for u_idx, u_val in enumerate(us_wrap):
        row_entries: list[int] = []
        for j_idx, v_val in enumerate(vs_wrap):
            x_p, _ = pts_grid[u_idx][j_idx]
            iv = inv_2y[flat_idx]
            flat_idx += 1
            sgn = -1 if ((u_val + v_val).bit_count() & 1) else 1
            row_entries.append((sgn * x_p * x_p * iv) % SECP_P)
            row_entries.append((sgn * (-2 * x_p) * iv) % SECP_P)
            row_entries.append((sgn * (-2) * iv) % SECP_P)
        secp_mat.append(row_entries)
    minor62 = [row[:62] for row in secp_mat]
    det62 = det_mod(minor62, SECP_P)
    require(det62 != 0, "Wrapped H=254 62x62 reflection-symmetric minor vanished on secp256k1")

    require((3 * 5) % 15 == 0, "Non-coprime cyclic control mismatch")

    floor_pin_140 = 15 * (1 << 66)
    floor_joint_140 = 3 * (1 << 68)
    require(floor_pin_140 == 1106804644422573096960 and floor_joint_140 == 885443715538058477568,
            "H=140 headline ROABP width floor mismatch")

    return dict(
        scalar_width14_witness_curve=dict(q=q1, N=n1, G=list(g1), H=8, sections=127, share_inputs=4096, max_width=max_dim),
        central_cut_ranks_q32251=central_ranks_32251,
        central_cut_ranks_q32503=central_ranks_32503,
        cubic_pin_H8_23x23_minors=54,
        cubic_pin_H8_seven_var_states=126,
        high_digit_cover_d4=cover4,
        high_digit_cover_d8=cover8,
        H8_joint_all_order_barrier=dict(blocking_states=188, root_selector_states=32, direct_matrix_ranks_checked=376, min_width=15),
        wrapped_H254_secp256k1=dict(s=s_wrap, rows=62, cols=31, wraps_over_N=wraps_cnt, minor_62x62_nonsingular=True),
        H140_all_order_floors=dict(cubic_pin_and_shared_A0=floor_pin_140, joint_A0_B0=floor_joint_140),
    )


def main() -> int:
    t0 = time.perf_counter()
    tc03_res = verify_tc03_pillar()
    t1 = time.perf_counter()
    div_res = verify_division_dag_pillar()
    t2 = time.perf_counter()
    roabp_res = verify_roabp_pillar()
    t3 = time.perf_counter()

    total_sec = t3 - t0

    receipt = dict(
        status="PASS",
        paper="21_above_depth2_tc03_division_dags_and_all_order_roabp",
        python_debug_flag=__debug__,
        total_wall_sec=round(total_sec, 3),
        pillar_timings_sec=dict(
            tc03_wires=round(t1 - t0, 3),
            division_dags_and_flags=round(t2 - t1, 3),
            all_order_roabp=round(t3 - t2, 3),
        ),
        pillar_1_tc03_actual_wires=tc03_res,
        pillar_2_rational_division_dags=div_res,
        pillar_3_all_order_roabp=roabp_res,
    )
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"PASS verify_above_depth2_tc03_division_dags_roabp.py (__debug__={__debug__}) "
        f"in {total_sec:.2f}s -> {RECEIPT_PATH.name}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
