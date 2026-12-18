#include "vendor/hydrogen.c"
#include <stdio.h>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif

/* Private child-process interface. Keys and payloads travel on inherited pipes. */
uint32_t pudding_cups_box_run(uint32_t mode) {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    const size_t overhead = hydro_kx_N_PACKET1BYTES + hydro_secretbox_HEADERBYTES;
    const char context[8] = "pcups-v1";
    hydro_kx_keypair local;
    hydro_kx_session_keypair session;
    uint8_t peer[hydro_kx_PUBLICKEYBYTES], header[4];
    if (hydro_init() != 0) return 1;
    if (mode == 0) {
        hydro_kx_keygen(&local);
        return fwrite(&local, 1, sizeof local, stdout) == sizeof local ? 0 : 1;
    }
    if (mode == 1) {
        if (fread(peer, 1, sizeof peer, stdin) != sizeof peer) return 1;
    } else if (mode == 2) {
        if (fread(&local, 1, sizeof local, stdin) != sizeof local) return 1;
    } else return 1;
    if (fread(header, 1, 4, stdin) != 4) return 1;
    size_t n = ((uint32_t)header[0]<<24) | ((uint32_t)header[1]<<16) | (header[2]<<8) | header[3];
    if (n > 6*1024*1024 || (mode == 2 && n < overhead)) return 1;
    size_t out_n = mode == 1 ? n + overhead : n - overhead;
    uint8_t *in = malloc(n+1), *out = malloc(out_n+1);
    int ok = in && out && fread(in, 1, n, stdin) == n;
    if (ok && mode == 1)
        ok = hydro_kx_n_1(&session, out, NULL, peer) == 0 &&
             hydro_secretbox_encrypt(out+hydro_kx_N_PACKET1BYTES,in,n,0,context,session.tx) == 0;
    else if (ok)
        ok = hydro_kx_n_2(&session,in,NULL,&local) == 0 &&
             hydro_secretbox_decrypt(out,in+hydro_kx_N_PACKET1BYTES,n-hydro_kx_N_PACKET1BYTES,0,context,session.rx) == 0;
    if (ok) ok = fwrite(out,1,out_n,stdout) == out_n;
    free(in);
    free(out);
    return ok ? 0 : 1;
}
