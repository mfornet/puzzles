import { svelte } from '@sveltejs/vite-plugin-svelte';
import { defineConfig } from 'vite';

export default defineConfig({
  // Relative asset paths, so the build can be served from any folder (e.g. GitHub Pages).
  base: './',
  plugins: [svelte()],
  worker: { format: 'es' },
  test: { include: ['test/**/*.test.ts'] },
});
